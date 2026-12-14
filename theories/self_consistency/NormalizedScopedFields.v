(** Complete auxiliary fields and scopes at every actual producer position.
    The original root reduction is charged once; descending into an annotated
    child introduces no new field or scope budget. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Reduction.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadback
  NormalizationReadbackScripts PositiveNormalizationReductionProfile
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeReduction
  NormalizedSourcePackets NormalizedSourceCoverage NormalizedTypingMemory
  NormalizedTypingMemoryUnique NormalizedScopeFields NormalizedSourceReductBounds
  NormalizedGradeSupport PositiveNormalizationMemory NormalizedAssemblyBounds
  CertificateTermFocus ScopedTermZipper ScopedQueryMoves ScopedQueryExecution WorkerReachability.
Module NormalizedScopedFields.
Import PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction
  NormalizedSourcePackets.NormalizedSourcePackets NormalizedSourceCoverage.NormalizedSourceCoverage
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedScopeFields.NormalizedScopeFields
  NormalizedSourceReductBounds.NormalizedSourceReductBounds
  NormalizedGradeSupport.NormalizedGradeSupport PositiveNormalizationMemory.PositiveNormalizationMemory
  NormalizedAssemblyBounds.NormalizedAssemblyBounds
  CertificateTermFocus.CertificateTermFocus ScopedTermZipper.ScopedTermZipper
  ScopedQueryMoves.ScopedQueryMoves ScopedQueryExecution.ScopedQueryExecution
  WorkerReachability.WorkerReachability.

Definition node_bounds (x:node) F K:=match x with Node G t=>
  exists D T (H:ContextData G D) (P:typ D t T),typing_fields P<=F /\ typing_scopes P<=K end.

Lemma child_bounds side x y F K:node_bounds x F K ->child_node side x=Some y ->node_bounds y F K.
Proof.
  destruct x as [n G t];intros [D [T [H [P [HF HK]]]]] E.
  destruct P as [n D i W|n D i W|
    n D Ann B A da a b PA HR PB|
    n D Ann body A B da a b PAnn HR PA PB HNB Pt|
    n D f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR HE];
    cbn [child_node] in E;try discriminate.
  - destruct (extend_context _ _ _ _ _ H PA) as [A2 [d [HC [ER [[PAN] [HA]]]]]].
    assert (EA:A=A2) by (eapply (proj1 script_unique);[exact HR|exact ER]);subst A2.
    cbn [typing_fields] in HF;cbn [typing_scopes] in HK;
      destruct side;injection E as <-;cbn [node_bounds].
    + exists (D&A),(𝓤 b),HA,PB;split;lia.
    + exists D,(𝓤 a),H,PA;split;lia.
  - destruct (extend_context _ _ _ _ _ H PAnn) as [A2 [d [HC [ER [[PAN] [HA]]]]]].
    assert (EA:A=A2) by (eapply (proj1 script_unique);[exact HR|exact ER]);subst A2.
    cbn [typing_fields] in HF;cbn [typing_scopes] in HK;
      destruct side;injection E as <-;cbn [node_bounds].
    + exists (D&A),B,HA,Pt;split;lia.
    + exists D,(𝓤 a),H,PAnn;split;lia.
  - cbn [typing_fields] in HF;cbn [typing_scopes] in HK;
      destruct side;injection E as <-;cbn [node_bounds].
    + exists D,A,H,Pu;split;lia.
    + exists D,(Π A B),H,Pf;split;lia.
Qed.
Theorem walk_bounds path:forall x y F K,
  node_bounds x F K ->walk path x=Some y ->node_bounds y F K.
Proof.
  induction path as [|side path IH];intros x y F K HX E;cbn [walk] in E.
  - injection E as <-;exact HX.
  - destruct (child_node side x) as [z|] eqn:EZ;[|discriminate].
    apply IH with (x:=z);[eapply child_bounds;eassumption|exact E].
Qed.
Theorem reached_bounds k (base D:Ctx nat k) source T
  (H:ContextData base D) (P:typ D source T) F K x:
  (forall u U (Q:typ D u U),reduces_to nat k source u ->typing_fields Q<=F /\ typing_scopes Q<=K) ->
  reached source x ->node_bounds (current base x) F K.
Proof.
  intros HP [actions [ps EX]].
  destruct (execute_connected _ _ _ _ _ EX) as [HC HL].
  pose proof (steps_rtc _ _ _ _ (connected_steps _ _ _ _ HC)) as HE.
  destruct (steps_preserve _ _ _ HE _ _ P) as [Q].
  eapply walk_bounds;[|exact (position_current _ base x)].
  exists D,T,H,Q;apply HP,HE.
Qed.
Theorem located_bounds k (base D:Ctx nat k) source T
  (H:ContextData base D) (P:typ D source T) F K n (G:Ctx nat n) t:
  (forall u U (Q:typ D u U),reduces_to nat k source u ->typing_fields Q<=F /\ typing_scopes Q<=K) ->
  located base source G t ->node_bounds (Node G t) F K.
Proof.
  intros HP [z [HR EG]].
  pose proof (reached_bounds _ _ _ _ _ H P F K (Focus z t) HP HR) as HB.
  cbn [current] in HB;rewrite EG in HB;exact HB.
Qed.
Theorem located_any k (base D:Ctx nat k) source T
  (H:ContextData base D) (P:typ D source T) F K n (G E:Ctx nat n) t U
  (HE:ContextData G E) (Q:typ E t U):
  (forall u U (Q:typ D u U),reduces_to nat k source u ->typing_fields Q<=F /\ typing_scopes Q<=K) ->
  located base source G t ->typing_fields Q<=F /\ typing_scopes Q<=K.
Proof.
  intros HP HR;destruct (located_bounds _ _ _ _ _ H P _ _ _ _ _ HP HR)
    as [D' [V [HD [PV [HF HK]]]]].
  pose proof (context_unique _ _ _ HD _ HE) as ED;subst D'.
  pose proof (proj1 (proj2 (proj2 NormalizedTypingMemoryUnique.NormalizedTypingMemoryUnique.unique
    _ _ _ _ PV _ Q))) as EF.
  pose proof (actual_typing _ _ _ _ _ PV Q) as EK;split;lia.
Qed.

Corollary located_cap k (base D:Ctx nat k) source T
  (H:ContextData base D) (P:typ D source T) R h n (G E:Ctx nat n) t U
  (HE:ContextData G E) (Q:typ E t U):
  typ_supported R P ->k<=cap R h ->memory_nodes (typing_memory P)<=cap R h ->
  located base source G t ->typing_fields Q<=cap R (h+R+33) /\ typing_scopes Q<=cap R (h+R+33).
Proof.
  intros HP Hk HM HR;apply (located_any _ _ _ _ _ H P _ _ _ _ _ _ _ HE Q);[|exact HR].
  intros u V Q' HE';exact (complete_reduct_cap _ _ _ _ P _ _ _ _ Q' HP Hk HM HE').
Qed.
End NormalizedScopedFields.
Print Assumptions NormalizedScopedFields.child_bounds.
Print Assumptions NormalizedScopedFields.reached_bounds.
Print Assumptions NormalizedScopedFields.located_any.
Print Assumptions NormalizedScopedFields.located_cap.
