(** Retain the original declaration classifiers along every reached context.
    These are bounded subderivations of the root or its actual reducts, not
    independent unbounded ContextData supplied to the internal invariant. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Reduction.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates PositiveNormalizationReadback
  NormalizationReadbackScripts PositiveNormalizationReductionProfile NormalizedTypeJudgments
  NormalizedTypeStructure NormalizedTypeReduction NormalizedSourcePackets NormalizedSourceCoverage
  NormalizedGradeSupport NormalizedTypingMemory NormalizedScopeFields
  CertificateTermFocus ScopedTermZipper ScopedQueryMoves ScopedQueryExecution WorkerReachability.
Module NormalizedContextDeclarations.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedSourceCoverage.NormalizedSourceCoverage NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedScopeFields.NormalizedScopeFields
  CertificateTermFocus.CertificateTermFocus ScopedTermZipper.ScopedTermZipper
  ScopedQueryMoves.ScopedQueryMoves ScopedQueryExecution.ScopedQueryExecution WorkerReachability.WorkerReachability.

Definition bounded {n G t T} (P:@typ n G t T) R F K:=
  typ_supported R P /\ typing_fields P<=F /\ typing_scopes P<=K.
Inductive declarations R F K : forall {n},Ctx nat n->Ctx nat n->Prop:=
| declarations_empty : declarations R F K ε ε
| declarations_extend n (G D:Ctx nat n) A A' a d (P:typ D A (𝓤 a)) :
    declarations R F K G D->bounded P R F K->readN A d=Some A'->
    declarations R F K (G&A) (D&A').
Definition node_data (x:node) R F K:=match x with Node G t=>
  exists D T (H:ContextData G D) (P:typ D t T),
    declarations R F K G D /\ bounded P R F K end.
Lemma child_data side x y R F K : node_data x R F K->child_node side x=Some y->node_data y R F K.
Proof.
  destruct x as [n G t];intros [D [T [H [P [HD [HP [HF HK]]]]]]] E.
  destruct P as [n D i W|n D i W|
    n D Ann B A da a b PA HR PB|
    n D Ann body A B da a b PAnn HR PA PB HNB Pt|
    n D f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR HE];
    cbn [child_node] in E;try discriminate.
  - destruct (extend_context _ _ _ _ _ H PA) as [A2 [d [HC [ER [[PAN] [HA]]]]]].
    assert (EA:A=A2) by (eapply (proj1 script_unique);[exact HR|exact ER]);subst A2.
    cbn [typ_supported] in HP;cbn [typing_fields] in HF;cbn [typing_scopes] in HK.
    destruct side;injection E as <-;cbn [node_data].
    + exists (D&A),(𝓤 b),HA,PB;split.
      * eapply declarations_extend with (P:=PA);[exact HD|unfold bounded;split;[tauto|split;lia]|exact HR].
      * unfold bounded;split;[tauto|split;lia].
    + exists D,(𝓤 a),H,PA;split;[exact HD|unfold bounded;split;[tauto|split;lia]].
  - destruct (extend_context _ _ _ _ _ H PAnn) as [A2 [d [HC [ER [[PAN] [HA]]]]]].
    assert (EA:A=A2) by (eapply (proj1 script_unique);[exact HR|exact ER]);subst A2.
    cbn [typ_supported] in HP;cbn [typing_fields] in HF;cbn [typing_scopes] in HK.
    destruct side;injection E as <-;cbn [node_data].
    + exists (D&A),B,HA,Pt;split.
      * eapply declarations_extend with (P:=PAnn);[exact HD|unfold bounded;split;[tauto|split;lia]|exact HR].
      * unfold bounded;split;[tauto|split;lia].
    + exists D,(𝓤 a),H,PAnn;split;[exact HD|unfold bounded;split;[tauto|split;lia]].
  - cbn [typ_supported] in HP;cbn [typing_fields] in HF;cbn [typing_scopes] in HK.
    destruct side;injection E as <-;cbn [node_data].
    + exists D,A,H,Pu;split;[exact HD|unfold bounded;split;[tauto|split;lia]].
    + exists D,(Π A B),H,Pf;split;[exact HD|unfold bounded;split;[tauto|split;lia]].
Qed.
Theorem walk_data path : forall x y R F K,node_data x R F K->walk path x=Some y->node_data y R F K.
Proof.
  induction path as [|side path IH];intros x y R F K HX E;cbn [walk] in E.
  - injection E as <-;exact HX.
  - destruct (child_node side x) as [z|] eqn:EZ;[|discriminate].
    apply IH with (x:=z);[eapply child_data;eassumption|exact E].
Qed.
Theorem closed_located source T (P:typ ε source T) R F K n (G:Ctx nat n) t :
  (forall u U (Q:typ ε u U),reduces_to nat 0 source u->bounded Q R F K)->
  located ε source G t->node_data (Node G t) R F K.
Proof.
  intros HP [z [[actions [ps EX]] EG]].
  destruct (execute_connected _ _ _ _ _ EX) as [HC HL].
  pose proof (steps_rtc _ _ _ _ (connected_steps _ _ _ _ HC)) as HE.
  destruct (steps_preserve _ _ _ HE _ _ P) as [Q].
  assert (HN:node_data (current ε (Focus z t)) R F K).
  { eapply walk_data;[|exact (position_current _ ε (Focus z t))].
    exists ε,T,context_empty,Q;split;[constructor|apply HP,HE]. }
  cbn [current] in HN;rewrite EG in HN;exact HN.
Qed.
End NormalizedContextDeclarations.
Print Assumptions NormalizedContextDeclarations.child_data.
Print Assumptions NormalizedContextDeclarations.walk_data.
Print Assumptions NormalizedContextDeclarations.closed_located.
