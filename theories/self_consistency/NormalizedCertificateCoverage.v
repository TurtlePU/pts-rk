(** Direct coverage of the unchanged six-rule checker by auxiliary normal
    types. Untyped original equality instructions are handled by readback
    coherence; original type uniqueness or normalization is not invoked. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy CertificateSubstitution CertificateConversionBounds
  CertificateParallelSpans PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedSourcePackets NormalizedSourceCoverage
  NormalizedPacketOperations NormalizedPacketSubstitution.
Module NormalizedCertificateCoverage.
Import NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelSpans.CertificateParallelSpans
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedSourceCoverage.NormalizedSourceCoverage NormalizedPacketOperations.NormalizedPacketOperations
  NormalizedPacketSubstitution.NormalizedPacketSubstitution.

Lemma checked_span n (e : EqualityCode n) (A B : Term nat n) :
  equality_check e=true -> term_eqb (equality_source e) A=true ->
  term_eqb (equality_target e) B=true -> span (rounds e) A B.
Proof.
  intros HC HS HT;apply term_eqb_correct in HS,HT.
  rewrite <-HS,<-HT;apply checked_join,HC.
Qed.

Theorem certificate_packet n (p : Certificate n) : forall (G D : Ctx nat n),
  ContextData G D -> check G p=true -> inhabited (TypePacket D (subject p) (type p)).
Proof.
  induction p as [n i|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n f u A B p IHp q IHq|
    n t A B a p IHp q IHq e];intros G D H HC;cbn [check] in HC;
    cbn [subject type];repeat rewrite andb_true_iff in HC.
  - constructor;exact (sort_packet _ _ i (context_wf _ _ _ H)).
  - apply term_eqb_correct in HC;subst A;constructor;exact (variable_packet _ _ _ H i).
  - destruct HC as [[[CP CQ] MP] MQ];apply matchesb_correct in MP,MQ.
    destruct (IHp _ _ H CP) as [P];destruct MP as [SP TP];rewrite SP,TP in P.
    pose (PA:=packet_sorted _ _ _ _ P).
    destruct (extend_context _ _ _ _ _ H PA) as [AN [da [CA [RA [[PAN] [HA]]]]]].
    destruct (IHq _ _ HA CQ) as [Q];destruct MQ as [SQ TQ];rewrite SQ,TQ in Q.
    constructor;exact (product_packet _ _ _ _ _ _ _ _ PA RA (packet_sorted _ _ _ _ Q)).
  - destruct HC as [[[CP CQ] MP] MQ];apply matchesb_correct in MP,MQ.
    destruct (IHp _ _ H CP) as [P];destruct MP as [SP TP];rewrite SP,TP in P.
    pose (PA:=packet_sorted _ _ _ _ P).
    destruct (extend_context _ _ _ _ _ H PA) as [AN [da [CA [RA [[PAN] [HA]]]]]].
    destruct (IHq _ _ HA CQ) as [Q];destruct MQ as [SQ TQ];rewrite SQ,TQ in Q.
    exact (lambda_packet _ _ _ _ _ _ _ _ _ PA CA RA PAN (raw_type_classifier Q) Q).
  - destruct HC as [[[CP CQ] MP] MQ];apply matchesb_correct in MP,MQ.
    destruct (IHp _ _ H CP) as [P],(IHq _ _ H CQ) as [Q].
    destruct MP as [SP TP],MQ as [SQ TQ];rewrite SP,TP in P;rewrite SQ,TQ in Q.
    exact (application_packet _ _ _ _ _ _ P Q).
  - destruct HC as [[[[[[CP CQ] MP] MQ] CE] ES] ET];apply matchesb_correct in MP,MQ.
    destruct (IHp _ _ H CP) as [P],(IHq _ _ H CQ) as [Q].
    destruct MP as [SP TP],MQ as [SQ TQ];rewrite SP,TP in P;rewrite SQ,TQ in Q.
    exact (retarget_packet _ _ _ _ _ _ _ P (packet_sorted _ _ _ _ Q)
      (checked_span _ _ _ _ CE ES ET)).
Qed.

Corollary checked_packet n (G D : Ctx nat n) (p : Certificate n) t A :
  ContextData G D -> checked G p t A -> inhabited (TypePacket D t A).
Proof.
  intros H [HC [HS HT]];destruct (certificate_packet _ p _ _ H HC) as [P].
  rewrite HS,HT in P;constructor;exact P.
Qed.

End NormalizedCertificateCoverage.
Print Assumptions NormalizedCertificateCoverage.checked_span.
Print Assumptions NormalizedCertificateCoverage.certificate_packet.
Print Assumptions NormalizedCertificateCoverage.checked_packet.
