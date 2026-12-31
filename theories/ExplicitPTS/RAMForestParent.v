From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMParents RAMAncestors PRAMScan PRAMProgram PRAMState
 PRAMClosed RadixMachine MachineRun RankBlocks.
Import ListNotations.

(** All minimum levels remain in distinct banks until the descending
    search finishes. Each active search address stays at most its lane. *)
Definition level xs r:=minimum (S (length xs)) (mirror xs) r.
Definition mirror_cmd n src dst:=Command n src src dst
  (Publish Lane (minusE (Const (S n)) (ReadAt LeftBank Lane))).
Definition minimum_cmd n base r:=Command n (base+r) (base+r) (base+S r) (min_code n (S n) (2^r)).
Fixpoint table n base r:=match r with 0=>[]|S k=>table n base k++[minimum_cmd n base k] end.
Definition at_level n base r p dst:=Command n p (base+r) dst (back_code n r).
Fixpoint search n base r tmp:=match r with 0=>[]|S k=>at_level n base k tmp tmp::search n base k tmp end.
Definition init n p:=Command n p p p (Publish Lane Lane).
Definition parent_cmd n p dst:=Command n p p dst (Publish Lane (minusE (ReadAt LeftBank Lane) (Const 1))).
Definition program n base stop tmp dst:=let h:=scan_depth n in mirror_cmd n stop base::table n base h++
  init n tmp::search n base h tmp++[parent_cmd n tmp dst].
Lemma mirror_effect xs m s b : RadixMachine.agrees (length xs) (m s) (ends xs)->
  let c:=mirror_cmd (length xs) s b in legal_stage (as_stage c m) /\ RadixMachine.agrees (length xs) (transition c m b) (level xs 0).
Proof.
  intros A c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto.
  intros i I;change (transition c m (destination c) i=level xs 0 i);rewrite (D i I).
  change (S (length xs)-m s i=data (S (length xs)) (mirror xs) i);rewrite mirror_at,A by assumption;reflexivity.
Qed.
Lemma minimum_effect xs b r m :let n:=length xs in RadixMachine.agrees n (m (b+r)) (level xs r)->
 let c:=minimum_cmd n b r in legal_stage (as_stage c m) /\ RadixMachine.agrees n (transition c m (b+S r)) (level xs (S r)).
Proof.
  intros n A c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto.
  intros i I;change (transition c m (destination c) i=level xs (S r) i);rewrite (D i I).
  cbn [c minimum_cmd lane_program incoming min_code minE execute eval ltE plusE calculate setreg left_port right_port banks snd];rewrite A by exact I.
  change (level xs (S r) i) with (Nat.min (level xs r i) (level xs r (i+2^r))).
  destruct (Nat.ltb_spec0 (i+2^r) n) as [K|K];cbn [Nat.eqb Nat.b2n].
  - rewrite A by exact K;destruct (Nat.ltb_spec0 (level xs r i) (level xs r (i+2^r)));cbn [Nat.b2n Nat.eqb];
      symmetry;[apply Nat.min_l|apply Nat.min_r];lia.
  - assert (O:level xs r (i+2^r)=S n) by (apply minimum_outside;unfold mirror;rewrite length_map;lia).
    rewrite O;destruct (Nat.ltb_spec0 (level xs r i) (S n));cbn [Nat.b2n Nat.eqb];symmetry;[apply Nat.min_l|apply Nat.min_r];lia.
Qed.
Lemma table_result xs base r m :let n:=length xs in RadixMachine.agrees n (m base) (level xs 0) ->
  let cs:=table n base r in Forall legal_stage (history cs m) /\
  forall j,j<=r->RadixMachine.agrees n (run cs m (base+j)) (level xs j).
Proof.
  intros n A;induction r as [|r [L T]];intro cs.
  - split;[constructor|];intros j J;replace j with 0 by lia;now rewrite Nat.add_0_r.
  - set (old:=run (table n base r) m);set (c:=minimum_cmd n base r).
    destruct (minimum_effect xs base r old (T r ltac:(lia))) as [S V];fold n c in S,V.
    unfold cs;cbn [table];rewrite run_app,history_app;fold old c;split;[apply Forall_app;split;[exact L|constructor;[exact S|constructor]]|].
    intros j J;cbn [run];destruct (Nat.eq_dec j (Datatypes.S r)) as [->|N];[exact V|].
    intros i I;rewrite untouched by (change (base+j<>base+Datatypes.S r);lia);apply T;assumption || lia.
Qed.
Definition fixed p cs:=Forall (fun c=>destination c=p) cs.
Lemma search_fixed n b r p : fixed p (search n b r p).
Proof. induction r;constructor;auto. Qed.
Lemma keep_fixed cs p m t:fixed p cs->t<>p->forall i,run cs m t i=m t i.
Proof. intros F N;apply prefix_retained;eapply Forall_impl;[|exact F];cbn;congruence. Qed.
Lemma back_effect xs b r p m A :let n:=length xs in RadixMachine.agrees n (m p) A ->RadixMachine.agrees n (m (b+r)) (level xs r)->
 (forall i,i<n -> A i<=i) ->
 let c:=at_level n b r p p in legal_stage (as_stage c m) /\RadixMachine.agrees n (transition c m p) (fun i=>back xs i (A i) r).
Proof.
  intros n V M B c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto.
  intros i I;change (transition c m (destination c) i=back xs i (A i) r);rewrite (D i I).
  cbn [c at_level back_code lane_program incoming execute snd eval calculate ltE minusE left_port right_port banks];rewrite V by assumption.
  unfold back,can_skip;fold n;change (minimum _ _ r) with (level xs r);
   destruct (Nat.ltb_spec0 (A i) (2^r)),(Nat.leb_spec0 (2^r) (A i));try lia;cbn [andb Nat.b2n Nat.eqb];auto.
  rewrite M by (pose proof (B i I);lia);destruct (n-i <? level xs r (A i-2^r));reflexivity.
Qed.
Lemma search_result xs b r :forall tmp m A, b+r<tmp ->
 let n:=length xs in (forall j,j<r->RadixMachine.agrees n (m (b+j)) (level xs j))->
 RadixMachine.agrees n (m tmp) A ->(forall i,i<n-> A i<=i)->
 let cs:=search n b r tmp in Forall legal_stage (history cs m) /\RadixMachine.agrees n (run cs m tmp) (locate xs r A).
Proof.
  induction r as [|r IH];intros tmp m A K n T V B cs;[split;[constructor|exact V]|].
  set (c:=at_level n b r tmp tmp);set (m0:=transition c m);set (next:=fun i=>back xs i (A i) r).
  destruct (back_effect xs b r tmp m A V (T r ltac:(lia)) B) as [L P];fold n c m0 next in L,P.
  destruct (IH tmp m0 next ltac:(lia)) as [S F].
  - intros j J i I;unfold m0;rewrite untouched by (change (b+j<>tmp);lia);apply T;assumption || lia.
  - exact P.
  - intros i I;unfold next,back;destruct (can_skip _ _ _ _);pose proof (B i I);lia.
  - split;[constructor;assumption|exact F].
Qed.
Lemma table_charge n b r :effort (table n b r)<=40*n*r /\time (table n b r)<=40*r.
Proof.
  induction r;[cbn;lia|];cbn [table];pose proof (append_charge (table n b r) [minimum_cmd n b r]);
    cbn [time effort minimum_cmd width lane_program budget expression_bound min_code minE plusE ltE Nat.add Nat.max] in H;nia.
Qed.
Lemma search_charge n b r tmp:effort (search n b r tmp)<=40*n*r /\time (search n b r tmp)<=40*r.
Proof.
  induction r;cbn [search effort time at_level width lane_program budget expression_bound back_code minusE ltE Nat.add Nat.max];nia.
Qed.
Theorem parent_program xs b stop tmp dst m :let n:=length xs in let r:=scan_depth n in b+r<tmp ->
  RadixMachine.agrees n (m stop) (ends xs) ->let cs:=program n b stop tmp dst in let out:=run cs m in
  RadixMachine.agrees n (out dst) (parents xs) /\Forall legal_stage (history cs m) /\
  effort cs<=n*(90*(r+1)) /\time cs<=90*(r+1).
Proof.
  intros n r B E cs out;set (a:=mirror_cmd n stop b);set (m1:=transition a m);set (t:=table n b r);
   set (m2:=run t m1);set (id:=init n tmp);set (m3:=transition id m2);
   set (q:=search n b r tmp);set (m4:=run q m3);set (fin:=parent_cmd n tmp dst).
  destruct (mirror_effect xs m stop b E) as [L M];fold n a m1 in L,M.
  destruct (table_result xs b r m1 M) as [LT T];fold n t m2 in LT,T.
  destruct (command_lane id m2 ltac:(intros;reflexivity)) as [LI ID].
  assert (I:RadixMachine.agrees n (m3 tmp) (fun j=>j)) by (intros j J;exact (ID j J)).
  destruct (search_result xs b r tmp m3 (fun j=>j) B) as [LQ Q].
  { intros j J i N;unfold m3;rewrite untouched by (change (b+j<>tmp);lia);apply T;assumption || lia. }
  { exact I. } { intros;lia. }
  fold n q m4 in LQ,Q.
  destruct (command_lane fin m4 ltac:(intros;reflexivity)) as [LF F].
  assert (Last:RadixMachine.agrees n (transition fin m4 dst) (parents xs)).
  { intros i J;change (transition fin m4 (destination fin) i=parents xs i);rewrite (F i J).
    change (m4 tmp i-1=parents xs i);rewrite Q by auto;reflexivity. }
  assert (C:cs=a::t++id::q++[fin]) by reflexivity.
  split;[unfold out;rewrite C;cbn [run];rewrite run_app;cbn [run];rewrite run_app;exact Last|].
  split.
  - rewrite C;cbn [history];fold m1;constructor;[exact L|];rewrite history_app;fold m2;apply Forall_app;split;[exact LT|].
    cbn [history];fold m3;constructor;[exact LI|];rewrite history_app;fold m4;apply Forall_app;split;[exact LQ|constructor;[exact LF|constructor]].
  - rewrite C;cbn [time effort];pose proof (append_charge t (id::q++[fin]));
    pose proof (append_charge q [fin]);pose proof (table_charge n b r) as TC;pose proof (search_charge n b r tmp) as QC;
    fold t in TC;fold q in QC;cbn [effort time a mirror_cmd id init fin parent_cmd width lane_program budget expression_bound minusE Nat.add] in *;nia.
Qed.
