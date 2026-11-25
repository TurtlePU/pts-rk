(** Original syntax traversals retain the source allowance in normalized
    binder contexts. ContextData connects every result to its exact RAW scope;
    no type-rank uniqueness from the original calculus is used. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadback
  NormalizationReadbackScripts PositiveNormalizationReductionProfile
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedSourcePackets
  NormalizedSourceCoverage NormalizedRedexAllowance NormalizedAllowanceReduction
  CertificateTermFocus ScopedTermZipper ScopedQueryMoves ScopedQueryExecution WorkerReachability.

Module NormalizedScopedAllowance.
Import PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedSourcePackets.NormalizedSourcePackets NormalizedSourceCoverage.NormalizedSourceCoverage
  NormalizedRedexAllowance.NormalizedRedexAllowance NormalizedAllowanceReduction.NormalizedAllowanceReduction
  CertificateTermFocus.CertificateTermFocus ScopedTermZipper.ScopedTermZipper
  ScopedQueryMoves.ScopedQueryMoves ScopedQueryExecution.ScopedQueryExecution
  WorkerReachability.WorkerReachability.

Definition node_bound (x : node) R :=
  match x with Node G t=>exists D T (H : ContextData G D) (P : typ D t T),allowance P<=R end.

Lemma child_bound side x y R : node_bound x R -> child_node side x=Some y -> node_bound y R.
Proof.
  destruct x as [n G t];intros [D [T [H [P HP]]]] E.
  destruct P as [n D i W|n D i W|
    n D Ann B A da a b PA HR PB|
    n D Ann body A B da a b PAnn HR PA PB HNB Pt|
    n D f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR HE];
    cbn [child_node] in E;try discriminate.
  - destruct (extend_context _ _ _ _ _ H PA) as [A2 [d [HC [ER [[PAN] [HA]]]]]].
    assert (EA : A=A2) by (eapply (proj1 script_unique);[exact HR|exact ER]);subst A2.
    cbn [allowance] in HP;destruct side;injection E as <-;cbn [node_bound].
    + exists (D & A),(𝓤 b),HA,PB;lia.
    + exists D,(𝓤 a),H,PA;lia.
  - destruct (extend_context _ _ _ _ _ H PAnn) as [A2 [d [HC [ER [[PAN] [HA]]]]]].
    assert (EA : A=A2) by (eapply (proj1 script_unique);[exact HR|exact ER]);subst A2.
    cbn [allowance] in HP;destruct side;injection E as <-;cbn [node_bound].
    + exists (D & A),B,HA,Pt;lia.
    + exists D,(𝓤 a),H,PAnn;lia.
  - cbn [allowance] in HP;destruct side;injection E as <-;cbn [node_bound].
    + exists D,A,H,Pu;lia.
    + exists D,(Π A B),H,Pf;lia.
Qed.

Theorem walk_bound path : forall x y R,
  node_bound x R -> walk path x=Some y -> node_bound y R.
Proof.
  induction path as [|side path IH];intros x y R HX E;cbn [walk] in E.
  - injection E as <-;exact HX.
  - destruct (child_node side x) as [z|] eqn:EZ;[|discriminate].
    apply IH with (x:=z);[eapply child_bound;eassumption|exact E].
Qed.

Theorem reached_bound k (base D : Ctx nat k) source T
  (H : ContextData base D) (P : typ D source T) R x :
  allowance P<=R -> reached source x -> node_bound (current base x) R.
Proof.
  intros HP [actions [ps EX]].
  destruct (execute_connected _ _ _ _ _ EX) as [HC HL].
  destruct (bounded_reduct _ _ _ (steps_rtc _ _ _ _ (connected_steps _ _ _ _ HC))
    _ _ P R HP) as [Q HQ].
  eapply walk_bound;[|exact (position_current _ base x)].
  exists D,T,H,Q;exact HQ.
Qed.

Theorem located_bound k (base D : Ctx nat k) source T
  (H : ContextData base D) (P : typ D source T) R n (G : Ctx nat n) t :
  allowance P<=R -> located base source G t -> node_bound (Node G t) R.
Proof.
  intros HP [z [HR EG]].
  pose proof (reached_bound _ _ _ _ _ H P R (Focus z t) HP HR) as HB.
  cbn [current] in HB;rewrite EG in HB;exact HB.
Qed.

Theorem located_any k (base D : Ctx nat k) source T
  (H : ContextData base D) (P : typ D source T) R n (G E : Ctx nat n) t U
  (HE : ContextData G E) (Q : typ E t U) :
  allowance P<=R -> located base source G t -> allowance Q<=R.
Proof.
  intros HP HR;destruct (located_bound _ _ _ _ _ H P _ _ _ _ HP HR)
    as [F [V [HF [PV HV]]]].
  pose proof (context_unique _ _ _ HF _ HE) as EF;subst F.
  pose proof (allowance_unique _ _ _ _ PV _ Q);lia.
Qed.

End NormalizedScopedAllowance.
Print Assumptions NormalizedScopedAllowance.child_bound.
Print Assumptions NormalizedScopedAllowance.walk_bound.
Print Assumptions NormalizedScopedAllowance.reached_bound.
Print Assumptions NormalizedScopedAllowance.located_bound.
Print Assumptions NormalizedScopedAllowance.located_any.
