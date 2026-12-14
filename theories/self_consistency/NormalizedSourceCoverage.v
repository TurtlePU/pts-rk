(** Coverage of all sixteen ORIGINAL explicit source rules. Normal contexts,
    raw-type classifiers and original strong normalization certificates are
    constructed simultaneously. This native existence theorem is not an EA
    deduction or a bound on its whole witness construction. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import ExplicitJudgments
  CertificateEqualityOperations CertificateConversionBounds CertificateParallelSpans
  PositiveNormalizationCertificates PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedSourcePackets NormalizedPacketOperations
  NormalizedPacketSubstitution ReadbackSpanCoherence.

Module NormalizedSourceCoverage.
Import CertificateEqualityOperations.CertificateEqualityOperations
  CertificateConversionBounds.CertificateConversionBounds CertificateParallelSpans.CertificateParallelSpans
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedPacketOperations.NormalizedPacketOperations NormalizedPacketSubstitution.NormalizedPacketSubstitution
  ReadbackSpanCoherence.ReadbackSpanCoherence.

Definition ContextCovered {n} (G : Ctx nat n) := exists D,inhabited (ContextData G D).
Definition TypingCovered {n} (G : Ctx nat n) t A :=
  exists D,inhabited (ContextData G D) /\ inhabited (TypePacket D t A).
Definition EqualityCovered {n} (G : Ctx nat n) t u A :=
  exists D,inhabited (ContextData G D) /\ inhabited (TypePacket D t A) /\ inhabited (TypePacket D u A).

Lemma align_typing n (G D : Ctx nat n) t A :
  ContextData G D -> TypingCovered G t A -> inhabited (TypePacket D t A).
Proof. intros H [E [[HE] P]]; pose proof (context_unique _ _ _ HE _ H) as EE; now subst E. Qed.
Lemma align_equality n (G D : Ctx nat n) t u A : ContextData G D -> EqualityCovered G t u A ->
  inhabited (TypePacket D t A) /\ inhabited (TypePacket D u A).
Proof. intros H [E [[HE] P]]; pose proof (context_unique _ _ _ HE _ H) as EE; now subst E. Qed.

Lemma extend_context n (G D : Ctx nat n) A a : ContextData G D -> typ D A (𝓤 a) ->
  exists AN da,checkN A da=true /\ readN A da=Some AN /\ inhabited (typ D AN (𝓤 a)) /\
    inhabited (ContextData (G & A) (D & AN)).
Proof.
  intros H PA; destruct (typed_readback _ _ _ _ PA) as [AN [da [CA [RA [HA [PAN]]]]]].
  exists AN,da; split; [exact CA|]; split; [exact RA|]; split; constructor; [exact PAN|].
  exact (context_extend G D A AN a da H PA CA RA PAN).
Qed.

Lemma source_span n G t u A (d : @ExplicitJudgments.ExplicitJudgments.equal n G t u A) :
  span (rounds (compile_equality d)) t u.
Proof. apply witnessed_span,compile_equality_witnessed. Qed.

Theorem source_coverage :
  (forall n (G : Ctx nat n),ExplicitJudgments.ExplicitJudgments.wf G -> ContextCovered G) /\
  (forall n (G : Ctx nat n) t A,ExplicitJudgments.ExplicitJudgments.typ G t A -> TypingCovered G t A) /\
  (forall n (G : Ctx nat n) t u A,ExplicitJudgments.ExplicitJudgments.equal G t u A -> EqualityCovered G t u A).
Proof.
  apply ExplicitJudgments.ExplicitJudgments.certificate_induction.
  - exists ε; constructor; exact context_empty.
  - intros n G A a dA [D [[HD] [QA]]].
    destruct (extend_context _ _ _ _ _ HD (packet_sorted _ _ _ _ QA)) as [AN [da [CA [RA [PAN HDA]]]]].
    exists (D & AN); exact HDA.
  - intros n G i dG [D [HD]]; exists D; split; constructor; [exact HD|exact (sort_packet _ _ i (context_wf _ _ _ HD))].
  - intros n G i dG [D [HD]]; exists D; split; constructor; [exact HD|exact (variable_packet _ _ _ HD i)].
  - intros n G A B a b dA [D [[HD] [QA]]] dB HB.
    pose (PA:=packet_sorted _ _ _ _ QA).
    destruct (extend_context _ _ _ _ _ HD PA) as [AN [da [CA [RA [[PAN] [HDA]]]]]].
    destruct (align_typing _ _ _ _ _ HDA HB) as [QB].
    exists D; split; constructor; [exact HD|exact (product_packet _ _ _ _ _ _ _ _ PA RA (packet_sorted _ _ _ _ QB))].
  - intros n G A B t a b dA [D [[HD] [QA]]] dB HB dt Ht.
    pose (PA:=packet_sorted _ _ _ _ QA).
    destruct (extend_context _ _ _ _ _ HD PA) as [AN [da [CA [RA [[PAN] [HDA]]]]]].
    destruct (align_typing _ _ _ _ _ HDA HB) as [QB],(align_typing _ _ _ _ _ HDA Ht) as [Qt].
    exists D; split; [constructor; exact HD|].
    exact (lambda_packet _ _ _ _ _ _ _ _ _ PA CA RA PAN (packet_sorted _ _ _ _ QB) Qt).
  - intros n G A B f u df [D [[HD] [Qf]]] du Hu.
    destruct (align_typing _ _ _ _ _ HD Hu) as [Qu].
    exists D; split; [constructor; exact HD|exact (application_packet _ _ _ _ _ _ Qf Qu)].
  - intros n G t A B a dt [D [[HD] [Qt]]] de He.
    destruct (align_equality _ _ _ _ _ _ HD He) as [[QA] [QB]].
    exists D; split; [constructor; exact HD|].
    exact (retarget_packet _ _ _ _ _ _ _ Qt (packet_sorted _ _ _ _ QB) (source_span _ _ _ _ _ de)).
  - intros n G t A dt [D [[HD] [Qt]]]; exists D; split; [constructor; exact HD|]; split; constructor; assumption.
  - intros n G t u A de [D [[HD] [[Qt] [Qu]]]]; exists D; split; [constructor; exact HD|]; split; constructor; assumption.
  - intros n G t u v A de [D [[HD] [[Qt] [Qu]]]] de' He'.
    destruct (align_equality _ _ _ _ _ _ HD He') as [[Qu'] [Qv]].
    exists D; split; [constructor; exact HD|]; split; constructor; assumption.
  - intros n G A B t u a b dA [D [[HD] [QA]]] dB HB dt Ht du Hu.
    pose (PA:=packet_sorted _ _ _ _ QA).
    destruct (extend_context _ _ _ _ _ HD PA) as [AN [da [CA [RA [[PAN] [HDA]]]]]].
    destruct (align_typing _ _ _ _ _ HDA HB) as [QB],(align_typing _ _ _ _ _ HDA Ht) as [Qt],
      (align_typing _ _ _ _ _ HD Hu) as [Qu].
    destruct (lambda_packet _ _ _ _ _ _ _ _ _ PA CA RA PAN (packet_sorted _ _ _ _ QB) Qt) as [QL].
    destruct (application_packet _ _ _ _ _ _ QL Qu) as [Qapp].
    assert (EN : normal_type Qu=AN) by (eapply (proj1 script_unique); [exact (type_readback Qu)|exact RA]).
    pose proof (packet_typing Qu) as PU; rewrite EN in PU.
    destruct (typed_readback _ _ _ _ PU) as [U [du' [CU [RU [HNU [PUN]]]]]].
    pose proof (proj1 (proj1 readback_formed _ _ _ _ RA)) as HNA.
    destruct (substitute_packet a n D AN u U du' t B a PAN HNA PU PUN CU RU (Nat.le_refl a) Qt) as [Qsub].
    exists D; split; [constructor; exact HD|]; split; constructor; assumption.
  - intros n G A A' B B' a b deA [D [[HD] [[QA] [QA']]]] deB HeB.
    pose (PA:=packet_sorted _ _ _ _ QA); pose (PA':=packet_sorted _ _ _ _ QA').
    destruct (extend_context _ _ _ _ _ HD PA) as [AN [da [CA [RA [[PAN] [HDA]]]]]].
    destruct (typed_readback _ _ _ _ PA') as [AN' [da' [CA' [RA' [HNA' [PAN']]]]]].
    pose proof (source_coherent _ _ _ _ _ deA _ _ _ _ RA RA') as EN; subst AN'.
    destruct (align_equality _ _ _ _ _ _ HDA HeB) as [[QB] [QB']].
    exists D; split; [constructor; exact HD|]; split; constructor.
    + exact (product_packet _ _ _ _ _ _ _ _ PA RA (packet_sorted _ _ _ _ QB)).
    + exact (product_packet _ _ _ _ _ _ _ _ PA' RA' (packet_sorted _ _ _ _ QB')).
  - intros n G A A' B t t' a b deA [D [[HD] [[QA] [QA']]]] det Het dB HB.
    pose (PA:=packet_sorted _ _ _ _ QA); pose (PA':=packet_sorted _ _ _ _ QA').
    destruct (extend_context _ _ _ _ _ HD PA) as [AN [da [CA [RA [[PAN] [HDA]]]]]].
    destruct (typed_readback _ _ _ _ PA') as [AN' [da' [CA' [RA' [HNA' [PAN']]]]]].
    pose proof (source_coherent _ _ _ _ _ deA _ _ _ _ RA RA') as EN; subst AN'.
    destruct (align_equality _ _ _ _ _ _ HDA Het) as [[Qt] [Qt']],(align_typing _ _ _ _ _ HDA HB) as [QB].
    destruct (lambda_packet _ _ _ _ _ _ _ _ _ PA CA RA PAN (packet_sorted _ _ _ _ QB) Qt) as [QL].
    destruct (lambda_packet _ _ _ _ _ _ _ _ _ PA' CA' RA' PAN' (packet_sorted _ _ _ _ QB) Qt') as [QR].
    pose proof (product_span n (rounds (compile_equality deA)) 0 A' A B B
      (span_symmetric _ _ _ _ (source_span _ _ _ _ _ deA)) (span_reflexive _ 0 B)) as EP.
    destruct (retarget_packet _ _ _ _ _ _ _ QR (raw_type_classifier QL) EP) as [QR'].
    exists D; split; [constructor; exact HD|]; split; constructor; assumption.
  - intros n G A B f f' u u' def [D [[HD] [[Qf] [Qf']]]] deu Heu.
    destruct (align_equality _ _ _ _ _ _ HD Heu) as [[Qu] [Qu']].
    destruct (application_packet _ _ _ _ _ _ Qf Qu) as [QL],(application_packet _ _ _ _ _ _ Qf' Qu') as [QR].
    pose proof (fixed_body_span n (rounds (compile_equality deu)) B u' u
      (span_symmetric _ _ _ _ (source_span _ _ _ _ _ deu))) as EP.
    destruct (retarget_packet _ _ _ _ _ _ _ QR (raw_type_classifier QL) EP) as [QR'].
    exists D; split; [constructor; exact HD|]; split; constructor; assumption.
  - intros n G t u A B a det [D [[HD] [[Qt] [Qu]]]] deA HeA.
    destruct (align_equality _ _ _ _ _ _ HD HeA) as [[QA] [QB]].
    destruct (retarget_packet _ _ _ _ _ _ _ Qt (packet_sorted _ _ _ _ QB) (source_span _ _ _ _ _ deA)) as [Qt'],
      (retarget_packet _ _ _ _ _ _ _ Qu (packet_sorted _ _ _ _ QB) (source_span _ _ _ _ _ deA)) as [Qu'].
    exists D; split; [constructor; exact HD|]; split; constructor; assumption.
Qed.

Corollary source_admission n (G : Ctx nat n) t A : ExplicitJudgments.ExplicitJudgments.typ G t A ->
  exists dt,checkN t dt=true.
Proof.
  intro P; destruct (proj1 (proj2 source_coverage) _ _ _ _ P) as [D [[HD] [Qt]]].
  destruct (packet_normalized _ _ _ _ Qt) as [N [dt [HC Hrest]]]; exists dt; exact HC.
Qed.

Corollary source_type_admission n (G : Ctx nat n) t A : ExplicitJudgments.ExplicitJudgments.typ G t A ->
  exists da,checkN A da=true.
Proof.
  intro P; destruct (proj1 (proj2 source_coverage) _ _ _ _ P) as [D [[HD] [Qt]]].
  exists (type_certificate Qt); exact (type_checked Qt).
Qed.

Corollary source_equal_readbacks n (G : Ctx nat n) t u A : ExplicitJudgments.ExplicitJudgments.equal G t u A ->
  exists dt du N,checkN t dt=true /\ checkN u du=true /\ readN t dt=Some N /\ readN u du=Some N.
Proof.
  intro P; destruct (proj2 (proj2 source_coverage) _ _ _ _ _ P) as [D [[HD] [[Qt] [Qu]]]].
  destruct (packet_normalized _ _ _ _ Qt) as [N [dt [CT [RT HN]]]],
    (packet_normalized _ _ _ _ Qu) as [M [du [CU [RU HM]]]].
  pose proof (source_coherent _ _ _ _ _ P _ _ _ _ RT RU) as EN; subst M.
  exists dt,du,N; repeat split; assumption.
Qed.

End NormalizedSourceCoverage.
Print Assumptions NormalizedSourceCoverage.align_typing.
Print Assumptions NormalizedSourceCoverage.align_equality.
Print Assumptions NormalizedSourceCoverage.extend_context.
Print Assumptions NormalizedSourceCoverage.source_span.
Print Assumptions NormalizedSourceCoverage.source_coverage.
Print Assumptions NormalizedSourceCoverage.source_admission.
Print Assumptions NormalizedSourceCoverage.source_type_admission.
Print Assumptions NormalizedSourceCoverage.source_equal_readbacks.
