From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMRows PRAMInlineProgram.
Import ListNotations.

(** The value of an exclusive-write cell after a barrier, computed only
    from the preceding memory and lane programs. The search describes
    the simultaneous hardware writes extensionally. Every processor
    executes its own [execute], issuing one physical write. *)
Definition barrier n m p k :=
  match find (fun i=>fst (execute m i initialized p)=?k) (seq 0 n) with
  | Some i=>snd (execute m i initialized p) | None=>0 end.
Definition completed s:=barrier (lanes s) (inputs s) (local s).
Lemma unique_map {A B} (f:A->B) xs : NoDup xs ->
  (forall i j, In i xs -> In j xs -> f i=f j -> i=j) -> NoDup (map f xs).
Proof. induction 1;intro F;cbn [map];constructor;[intros I;apply in_map_iff in I as [j [E J]];
  assert (j=x) by (apply F;auto with datatypes);congruence|apply IHNoDup;intros;apply F;auto with datatypes]. Qed.
Lemma barrier_exact s k : legal_stage s -> k<lanes s -> completed s k=output s k.
Proof.
  intros [L U] K;unfold completed,barrier;fold (write_at s).
  set (xs:=seq 0 (lanes s));set (dst:=fun i=>fst (write_at s i)).
  assert (M:forall i,In i xs <-> i<lanes s) by (intro i;unfold xs;rewrite in_seq;lia).
  assert (I:In k (map dst xs)).
  { apply (@NoDup_length_incl nat (map dst xs) xs).
    - apply unique_map;[apply seq_NoDup|intros;apply U;now apply M || assumption].
    - rewrite length_map;lia.
    - intros y Y;apply in_map_iff in Y as [i [<- I]];apply M,L,M;assumption.
    - now apply M. }
  apply in_map_iff in I as [i [D I]]. unfold dst in D.
  destruct (find _ _) as [j|] eqn:E.
  - apply find_some in E as [J T];apply Nat.eqb_eq in T;specialize (L j (proj1 (M j) J));congruence || (rewrite <- T;intuition).
  - pose proof (find_none _ _ E _ I) as X;change ((fst (write_at s i)=?k)=false) in X;rewrite D,Nat.eqb_refl in X; discriminate.
Qed.

(** A bank file contains word arrays named by small indices. A command
    names every input bank and its destination. It advances the file by
    a barrier, preserving all other banks. Read-only aliases are legal. *)
Definition store:=nat->bank.
Record command:=Command { width:nat; left_port:nat; right_port:nat; destination:nat; lane_program:program }.
Definition incoming (m:store) c:=banks (m (left_port c)) (m (right_port c)).
Definition transition c (m:store) : store :=fun p=>
  if p=?destination c then barrier (width c) (incoming m c) (lane_program c) else m p.
Fixpoint run cs (m:store) :=match cs with []=>m|c::rest=>run rest (transition c m) end.
Definition as_stage c m:=Stage (width c) (incoming m c) (lane_program c) (transition c m (destination c)).
Fixpoint history cs m:=match cs with []=>[]|c::rest=>as_stage c m::history rest (transition c m) end.
Lemma run_app xs ys m : run (xs++ys) m=run ys (run xs m).
Proof. revert m;induction xs;intros;cbn [run List.app];auto. Qed.
Lemma history_app xs ys m : history (xs++ys) m=history xs m++history ys (run xs m).
Proof. revert m;induction xs;intros;cbn [history run List.app];f_equal;auto. Qed.
Lemma identity_writes n m p : (forall i, i<n -> fst (execute m i initialized p)=i) ->
  forall i,i<n -> barrier n m p i=snd (execute m i initialized p).
Proof.
  intros U i I;set (s:=Stage n m p (fun j=>snd (execute m j initialized p))).
  change (completed s i=output s i);apply barrier_exact;auto.
  split; unfold write_at; cbn [s lanes inputs local output];intros;rewrite ?U in * by assumption;auto.
Qed.
Lemma command_lane c m :
  (forall i,i<width c -> fst (execute (incoming m c) i initialized (lane_program c))=i) ->
  legal_stage (as_stage c m) /\ forall i,i<width c -> transition c m (destination c) i=
    snd (execute (incoming m c) i initialized (lane_program c)).
Proof.
  intro D;assert (E:forall i,i<width c->transition c m (destination c) i=snd (execute (incoming m c) i initialized (lane_program c))) by
    (intros;unfold transition;rewrite Nat.eqb_refl;apply identity_writes;auto).
  split;auto;split;unfold write_at;cbn [as_stage inputs local lanes output];intros;rewrite ?D in * by assumption;auto.
Qed.
Definition add_round n port t:=Command n port port port (scan_code (2^t)).
Fixpoint scan_commands n port rounds:=match rounds with 0=>[]|S r=>scan_commands n port r++[add_round n port r] end.
Lemma scan_linked n p r m : let final:=run (scan_commands n p r) m in
  (forall i,i<n -> final p i=scan (m p) r i) /\
  Forall legal_stage (history (scan_commands n p r) m) /\
  work (history (scan_commands n p r) m)<=16*n*r /\ span (history (scan_commands n p r) m)<=16*r.
Proof.
  induction r as [|r [I [L [W T]]]];[cbn;split;[auto|];split;[constructor|lia]|].
  cbn [scan_commands];rewrite run_app,history_app;set (z:=run (scan_commands n p r) m).
  set (c:=add_round n p r);set (s:=as_stage c z).
  destruct (command_lane c z ltac:(intros;reflexivity)) as [S E].
  cbn [width destination] in E;fold s in S.
  cbn [run history];fold z s;split.
  - intros i B;specialize (E i B);change (transition c z p i=snd (execute (incoming z c) i initialized (lane_program c))) in E;rewrite E.
    cbn [c add_round incoming left_port right_port lane_program execute scan_code eval calculate ltE plusE minusE banks snd initialized scan];unfold scan_round.
    destruct (Nat.ltb_spec i (2^r)),(Nat.leb_spec (2^r) i);cbn [Nat.b2n Nat.eqb];try lia;rewrite !I by lia;reflexivity.
  - split;[apply Forall_app;split;auto;now constructor|].
    rewrite work_app,span_app,work_cons,span_cons;change (work []) with 0;change (span []) with 0.
    pose proof (stage_work_bound s) as A;pose proof (stage_span_bound s) as B.
    cbn [s as_stage c add_round width lanes local lane_program budget expression_bound scan_code ltE minusE plusE Nat.max Nat.add] in A,B;nia.
Qed.

Definition negate_cmd n src dst:=Command n src src dst (Publish Lane (eqE (ReadAt LeftBank Lane) (Const 0))).
Definition all_cmd n buf result:=Command 1 buf buf result
  (Publish Lane (eqE (beforeE (Const n)) (Const 0))).
Definition conjunction n src buf result:= [negate_cmd n src buf] ++ scan_commands n buf (scan_depth n) ++ [all_cmd n buf result].
Lemma prefix_agrees a b n : (forall i,i<n->a i=b i)->PRAMScan.prefix a n=PRAMScan.prefix b n.
Proof. induction n;[reflexivity|];intro E;cbn [PRAMScan.prefix];rewrite IHn,E;auto with arith. Qed.
Lemma uniform_blocks c m : forall (d:nat), budget (lane_program c)<=d ->
  stage_work (as_stage c m)<=width c*d /\stage_span (as_stage c m)<=d.
Proof. intros;pose proof (stage_work_bound (as_stage c m));pose proof (stage_span_bound (as_stage c m));cbn [as_stage lanes local] in *;nia. Qed.
Theorem conjunction_run n src buf result m :
  let cmds:=conjunction n src buf result in let tr:=history cmds m in let v:=run cmds m result 0 in
  Forall legal_stage tr /\ work tr<=32*(n+1)*(scan_depth n+1) /\ span tr<=32*(scan_depth n+1) /\
  (v=1 <-> forall i,i<n->m src i<>0) /\ (v=0 \/ v=1).
Proof.
  intros cmds tr v;set (a:=negate_cmd n src buf);set (b:=all_cmd n buf result).
  set (old:=transition a m);set (cs:=scan_commands n buf (scan_depth n));set (sc:=run cs old).
  destruct (command_lane a m ltac:(intros;reflexivity)) as [L A].
  destruct (command_lane b sc ltac:(intros;reflexivity)) as [R B].
  destruct (scan_linked n buf (scan_depth n) old) as [Scan [Good [W S]]];fold cs sc in W,S,Good,Scan.
  specialize (B 0 Nat.lt_0_1);unfold cmds,conjunction in tr,v;fold a b cs in tr,v.
  assert (V:v=Nat.b2n (PRAMScan.prefix (old buf) n=?0)).
  { unfold v;cbn [List.app run];rewrite run_app;change (transition b sc (destination b) 0=Nat.b2n (PRAMScan.prefix (old buf) n=?0));rewrite B.
    cbn [b all_cmd lane_program execute snd eval eqE calculate];rewrite (before_value (Const n) n _ _ _ eq_refl).
    cbn [incoming b all_cmd right_port banks]. unfold before; destruct n as [|k];[reflexivity|].
    rewrite Scan,scan_inclusive by lia;reflexivity. }
  assert (Eq:PRAMScan.prefix (old buf) n=PRAMScan.prefix (indicator_zero (fun i=>negb (m src i=?0))) n).
  { apply prefix_agrees;intros i I;specialize (A _ I);unfold old;change buf with (destination a);rewrite A.
    cbn [a negate_cmd lane_program execute snd eval eqE calculate incoming left_port banks];
      unfold indicator_zero;destruct (m src i=?0);reflexivity. }
  assert (T:tr=as_stage a m::history cs old++[as_stage b sc]).
  { unfold tr;cbn [List.app history];rewrite history_app;reflexivity. }
  rewrite T,V,Eq;split;[constructor;auto;apply Forall_app;split;[auto|now constructor]|].
  rewrite work_cons,span_cons,work_app,span_app,work_cons,span_cons;
  change (work []) with 0;change (span []) with 0.
  pose proof (uniform_blocks a m 8 ltac:(simpl;lia)) as [AW AS].
  pose proof (uniform_blocks b sc 16 ltac:(simpl;lia)) as [BW BS].
  change (width a) with n in AW;change (width b) with 1 in BW.
  split;[nia|];split;[lia|];split.
  - assert (One:forall b,Nat.b2n b=1 <-> b=true) by (intros [];intuition discriminate).
    rewrite One,Nat.eqb_eq,bad_sum_zero. split;intros H i I;specialize (H i I);
      rewrite ?negb_true_iff,?Nat.eqb_neq in *;auto.
  - match goal with |- Nat.b2n ?f=0 \/ _ => destruct f;cbn;auto end.
Qed.
