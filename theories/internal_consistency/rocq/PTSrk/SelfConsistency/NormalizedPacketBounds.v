(** Raw-source bounds for the normalized context and packet classifiers.
    Normalized declaration sizes are deliberately not used as rank budgets.
    These are bounds on actual constructed packets, not source assumptions. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Rank SortBounds.
From PTSrk.SelfConsistency Require Import CertificateMass
  PositiveNormalizationReadback NormalizedTypeJudgments NormalizedSourcePackets
  NormalizedSyntaxBounds.

Module NormalizedPacketBounds.
Import RankEstimate CertificateMass.CertificateMass
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedSyntaxBounds.NormalizedSyntaxBounds.

Theorem context_literals n (G D : Ctx nat n) (P : ContextData G D) :
  forall d, ContextLiterals G d -> ContextLiterals D d.
Proof.
  induction P as [|n G D A AN a da P IH PA CA RA PAN]; intros d HG.
  - exact I.
  - destruct HG as [HG HA]; split; [apply IH,HG|].
    pose proof (readback_literals _ _ _ _ RA); lia.
Qed.

Theorem context_grades n (G D : Ctx nat n) (P : ContextData G D) d :
  ContextLiterals G d -> ContextGrades D (d+context_mass G).
Proof.
  intros HG i; destruct (context_lookup _ _ _ P i) as [a PA da CA RA PAN].
  pose proof (sort_grade _ _ _ _ _ PA (context_literals _ _ _ P d HG)
    (index_literal_bound G d HG i)) as Ha.
  pose proof (lookup_nodes _ G i) as HN.
  exists a; split; [lia|constructor; exact PAN].
Qed.

Theorem packet_grade n (G D : Ctx nat n) (P : ContextData G D) t A
  (Q : TypePacket D t A) d :
  ContextLiterals G d -> maxRankLiteral A<=d -> type_grade Q<=d+nodes A.
Proof.
  intros HG HA; exact (sort_grade _ _ _ _ _ (raw_type_classifier Q)
    (context_literals _ _ _ P d HG) HA).
Qed.

Theorem subject_classifier_grade n (G D : Ctx nat n) (P : ContextData G D) t T
  (Q : typ D t T) d :
  ContextLiterals G d -> maxRankLiteral t<=d ->
  forall r,typ D T (𝓤 r) -> r<=d+context_mass G+nodes t.
Proof.
  intros HG HT r QR.
  eapply classifier_grade with (R:=d+context_mass G); try eassumption.
  - eapply context_literals_mono; [apply (context_literals _ _ _ P d HG)|lia].
  - exact (context_grades _ _ _ P d HG).
  - lia.
Qed.

Theorem packet_normal_literals n (D : Ctx nat n) t A (Q : TypePacket D t A) :
  maxRankLiteral (normal_type Q)<=maxRankLiteral A.
Proof. apply (readback_literals _ _ _ _ (type_readback Q)). Qed.

End NormalizedPacketBounds.
Print Assumptions NormalizedPacketBounds.context_literals.
Print Assumptions NormalizedPacketBounds.context_grades.
Print Assumptions NormalizedPacketBounds.packet_grade.
Print Assumptions NormalizedPacketBounds.subject_classifier_grade.
Print Assumptions NormalizedPacketBounds.packet_normal_literals.
