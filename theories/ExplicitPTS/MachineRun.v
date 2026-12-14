From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMScan PRAMProgram PRAMState.
Import ListNotations.

Fixpoint effort cs:=match cs with []=>0|c::cs=>width c*budget (lane_program c)+effort cs end.
Fixpoint time cs:=match cs with []=>0|c::cs=>budget (lane_program c)+time cs end.
Lemma charged cs m : work (history cs m)<=effort cs /\ span (history cs m)<=time cs.
Proof. revert m;induction cs;intro m;[cbn;lia|]. cbn [effort time history];rewrite work_cons,span_cons;
  pose proof (stage_work_bound (as_stage a m));pose proof (stage_span_bound (as_stage a m));cbn [as_stage local lanes] in *;
  specialize (IHcs (transition a m));lia. Qed.
Lemma append_charge cs ds : effort (cs++ds)=effort cs+effort ds /\time (cs++ds)=time cs+time ds.
Proof. induction cs;cbn [List.app time effort] in *;lia. Qed.
Definition same (a b:memory):=forall s i,a s i=b s i.
Lemma eval_same a b i r e : same a b ->eval a i r e=eval b i r e.
Proof. intro M;induction e;cbn [eval];rewrite ?IHe,?IHe1,?IHe2,?IHe3;auto. Qed.
Lemma execute_same a b i r p : same a b ->execute a i r p=execute b i r p.
Proof. intro M;revert r;induction p;intro rho;cbn [execute];rewrite !(eval_same a b) by exact M;
  auto;destruct (_=?0);auto. Qed.
Lemma untouched c m p : p<>destination c->forall i,transition c m p i=m p i.
Proof. intros N i;unfold transition;now rewrite (proj2 (Nat.eqb_neq _ _) N). Qed.
Lemma outside c m : legal_stage (as_stage c m) -> forall i,width c<=i ->transition c m (destination c) i=0.
Proof.
  intros [L _] i I;unfold transition,barrier;rewrite Nat.eqb_refl;destruct (find _ _) as [j|] eqn:E;auto.
  apply find_some in E as [J V];apply in_seq in J;apply Nat.eqb_eq in V;specialize (L j ltac:(change (j<width c);lia)).
  unfold write_at in L;cbn [as_stage inputs local lanes] in L;lia.
Qed.
Lemma store_rows c m f :
  (forall i,i<width c-> execute (incoming m c) i initialized (lane_program c)=(i,f i)) ->
  (forall i,width c<=i->f i=0) ->legal_stage (as_stage c m) /\forall i,transition c m (destination c) i=f i.
Proof.
  intros E O;destruct (command_lane c m ltac:(intros;rewrite E by assumption;reflexivity)) as [L A].
  split;[exact L|];intro i;destruct (Nat.lt_ge_cases i (width c));[now rewrite A,E by auto|now rewrite outside,O by auto].
Qed.
