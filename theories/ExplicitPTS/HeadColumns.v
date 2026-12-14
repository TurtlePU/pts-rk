From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RecordRequests FileBindings PhysicalHeads RecordCodec
  PRAMScan PRAMProgram PRAMState MachineRun BankLayout HeadProgram.
Import ListNotations.

(** Six contiguous columns, assembled from the outputs of the framing and
    ancestor passes. Each command reads the preceding packed suffix. *)
Fixpoint gather n ps dst:=match ps with
 |[]=>[] |p::rest=>gather n rest dst++[concatenate n (length rest*n) p 0 dst 0 dst] end.
Lemma gather_keeps n ps dst m p :p<>dst->forall i,run (gather n ps dst) m p i=m p i.
Proof. induction ps;intros N i;[reflexivity|cbn [gather];rewrite run_app;cbn [run];rewrite untouched;auto]. Qed.
Lemma gathered n ps dst m : ~In dst ps ->
  let cs:=gather n ps dst in Forall legal_stage (history cs m) /\
  forall j p,nth_error ps j=Some p->forall i,i<n->run cs m dst (j*n+i)=m p i.
Proof.
  induction ps as [|p ps IH];intros Fresh cs;[split;[constructor|destruct j;discriminate]|].
  assert (N:p<>dst /\ ~In dst ps) by (cbn [In] in Fresh;intuition congruence).
  destruct (IH (proj2 N)) as [L A];set (s:=run (gather n ps dst) m).
  destruct (concatenate_effect n (length ps*n) p 0 dst 0 dst s) as [Legal [Left [Right _]]].
  unfold cs;cbn [gather];rewrite history_app,run_app;fold s;split;[apply Forall_app;split;[exact L|cbn [history];constructor;[assumption|constructor]]|].
  intros [|j] port X i I;cbn [nth_error] in X;cbn [run Nat.mul Nat.add].
  - injection X as <-;specialize (Left _ I);cbn [Nat.add] in Left;rewrite Left;apply gather_keeps, N.
  - assert (J:j<length ps) by (apply nth_error_Some;congruence).
    replace (n+j*n+i) with (n+(j*n+i)) by lia;rewrite (Right (j*n+i) ltac:(nia));apply (A _ _ X _ I).
Qed.
Definition sources:=[1;3;2;41;45;44].
Definition port c:=nth (index c) sources 0.
Definition supplies xs (m:store):=forall c i,i<length xs->m (port c) i=HeadProgram.value xs c i.
Definition preparation n:=gather n sources 100++[HeadProgram.command n 100 46 101].
Lemma prepared xs k m:supplies xs m->m 46 0=k->
 let cs:=preparation (length xs) in Forall legal_stage (history cs m) /\
 (forall i,i<length xs->run cs m 101 i=encode (rank_before xs (file_indices xs k) i)) /\
 forall p,p<>100->p<>101->forall i,run cs m p i=m p i.
Proof.
  intros V K cs;set (n:=length xs);set (s:=run (gather n sources 100) m).
  destruct (gathered n sources 100 m ltac:(cbn;intuition discriminate)) as [L A].
  set (c:=HeadProgram.command n 100 46 101);assert (W:HeadProgram.holds xs (incoming s c)).
  { intros col i I;change (s 100 (index col*n+i)=HeadProgram.value xs col i);unfold s;
    rewrite (A (index col) (port col) ltac:(destruct col;reflexivity) i I);apply V,I. }
  assert (C:s 46 0=k) by (unfold s;rewrite gather_keeps;congruence).
  destruct (prepared_heads xs k 100 46 101 s W C) as [U B].
  unfold cs,preparation;fold n;rewrite history_app,run_app;fold s c;split;[apply Forall_app;split;[exact L|cbn [history];constructor;[assumption|constructor]]|].
  cbn [run];split;[exact B|];intros p P Q i;rewrite untouched by exact Q;apply gather_keeps,P.
Qed.
Lemma gather_size n ps d:
 effort (gather n ps d)<=20*n*length ps*(1+length ps) /\time (gather n ps d)<=20*length ps.
Proof.
  induction ps;[cbn;lia|cbn [gather length];destruct (append_charge (gather n ps d) [concatenate n (length ps*n) a 0 d 0 d]) as [A B];
   rewrite A,B;cbn [effort time concatenate read_word width lane_program budget expression_bound plusE minusE ltE Nat.max Nat.add];nia].
Qed.
Lemma fixed_bound n t:expression_bound (HeadProgram.compile n t)=expression_bound (HeadProgram.compile 0 t).
Proof. induction t;cbn [HeadProgram.compile expression_bound plusE minusE ltE eqE];try destruct c;congruence. Qed.
Definition head_budget:=20*6*7+budget (Publish Lane (HeadProgram.compile 0 head)).
Lemma preparation_size n:effort (preparation n)<=n*head_budget /\ time (preparation n)<=head_budget.
Proof.
  unfold preparation,head_budget;destruct (append_charge (gather n sources 100) [HeadProgram.command n 100 46 101]) as [A B].
  rewrite A,B;pose proof (gather_size n sources 100) as [U V];change (length sources) with 6 in *.
  cbn [effort time HeadProgram.command lane_program width budget];rewrite fixed_bound;nia.
Qed.
