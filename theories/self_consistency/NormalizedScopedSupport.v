(** Whole-source literal support gives one grade bound for every reached
    producer position. Descent has no depth cost; the two successors below
    are charged once, for reduction and arbitrary-witness comparison. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadback
  NormalizationReadbackScripts PositiveNormalizationReductionProfile
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeReduction
  NormalizedSourcePackets NormalizedSourceCoverage NormalizedGradeSupport NormalizedLiteralSupport
  CertificateTermFocus ScopedTermZipper ScopedQueryMoves ScopedQueryExecution WorkerReachability.
Module NormalizedScopedSupport.
Import PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction
  NormalizedSourcePackets.NormalizedSourcePackets NormalizedSourceCoverage.NormalizedSourceCoverage
  NormalizedGradeSupport.NormalizedGradeSupport NormalizedLiteralSupport.NormalizedLiteralSupport
  CertificateTermFocus.CertificateTermFocus ScopedTermZipper.ScopedTermZipper
  ScopedQueryMoves.ScopedQueryMoves ScopedQueryExecution.ScopedQueryExecution
  WorkerReachability.WorkerReachability.

Definition node_supported (x:node) R:=match x with Node G t=>
  exists D T (H:ContextData G D) (P:typ D t T),typ_supported R P end.
Lemma child_supported side x y R:node_supported x R ->child_node side x=Some y ->node_supported y R.
Proof.
  destruct x as [n G t];intros [D [T [H [P HP]]]] E.
  destruct P as [n D i W|n D i W|
    n D Ann B A da a b PA HR PB|
    n D Ann body A B da a b PAnn HR PA PB HNB Pt|
    n D f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR HE];
    cbn [child_node] in E;try discriminate.
  - destruct (extend_context _ _ _ _ _ H PA) as [A2 [d [HC [ER [[PAN] [HA]]]]]].
    assert (EA:A=A2) by (eapply (proj1 script_unique);[exact HR|exact ER]);subst A2.
    cbn [typ_supported] in HP;destruct side;injection E as <-;cbn [node_supported].
    + exists (D&A),(𝓤 b),HA,PB;tauto.
    + exists D,(𝓤 a),H,PA;tauto.
  - destruct (extend_context _ _ _ _ _ H PAnn) as [A2 [d [HC [ER [[PAN] [HA]]]]]].
    assert (EA:A=A2) by (eapply (proj1 script_unique);[exact HR|exact ER]);subst A2.
    cbn [typ_supported] in HP;destruct side;injection E as <-;cbn [node_supported].
    + exists (D&A),B,HA,Pt;tauto.
    + exists D,(𝓤 a),H,PAnn;tauto.
  - cbn [typ_supported] in HP;destruct side;injection E as <-;cbn [node_supported].
    + exists D,A,H,Pu;tauto.
    + exists D,(Π A B),H,Pf;tauto.
Qed.
Theorem walk_supported path:forall x y R,
  node_supported x R ->walk path x=Some y ->node_supported y R.
Proof.
  induction path as [|side path IH];intros x y R HX E;cbn [walk] in E.
  - injection E as <-;exact HX.
  - destruct (child_node side x) as [z|] eqn:EZ;[|discriminate].
    apply IH with (x:=z);[eapply child_supported;eassumption|exact E].
Qed.
Theorem reached_supported k (base D:Ctx nat k) source T
  (H:ContextData base D) (P:typ D source T) R x:
  typ_supported R P ->reached source x ->node_supported (current base x) (S R).
Proof.
  intros HP [actions [ps EX]].
  destruct (execute_connected _ _ _ _ _ EX) as [HC HL].
  pose proof (steps_rtc _ _ _ _ (connected_steps _ _ _ _ HC)) as HE.
  destruct (steps_preserve _ _ _ HE _ _ P) as [Q].
  eapply walk_supported;[|exact (position_current _ base x)].
  exists D,T,H,Q;apply (reduct_support _ _ _ _ P R);assumption.
Qed.
Theorem located_supported k (base D:Ctx nat k) source T
  (H:ContextData base D) (P:typ D source T) R n (G:Ctx nat n) t:
  typ_supported R P ->located base source G t ->node_supported (Node G t) (S R).
Proof.
  intros HP [z [HR EG]].
  pose proof (reached_supported _ _ _ _ _ H P R (Focus z t) HP HR) as HB.
  cbn [current] in HB;rewrite EG in HB;exact HB.
Qed.
Theorem located_any k (base D:Ctx nat k) source T
  (H:ContextData base D) (P:typ D source T) R n (G E:Ctx nat n) t U
  (HE:ContextData G E) (Q:typ E t U):
  typ_supported R P ->located base source G t ->typ_supported (S (S R)) Q.
Proof.
  intros HP HR;destruct (located_supported _ _ _ _ _ H P _ _ _ _ HP HR)
    as [D' [V [HD [PV HV]]]].
  pose proof (context_unique _ _ _ HD _ HE) as ED;subst D'.
  apply (actual_support _ _ _ _ _ PV Q),HV.
Qed.
End NormalizedScopedSupport.
Print Assumptions NormalizedScopedSupport.child_supported.
Print Assumptions NormalizedScopedSupport.reached_supported.
Print Assumptions NormalizedScopedSupport.located_any.
