(** Coherence of successful readbacks through counted SOURCE equality spans.
    The common reduct and returned weak scripts have explicit bounds. This
    does not yet bound all intermediate standardization proofs in EA. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction AbstractRewriting Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationCertificates
  PositiveNormalizationSerialization PositiveNormalizationReadback NormalizationReadbackScripts
  StandardReadback ReadbackTransport CertificateConversionBounds CertificateParallelSpans CertificateEqualityOperations
  ExplicitJudgments ExplicitRuleCodes ExplicitSourceSize ExplicitConversionBounds.

Module ReadbackSpanCoherence.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  StandardReadback.StandardReadback ReadbackTransport.ReadbackTransport
  CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelSpans.CertificateParallelSpans.

Lemma path_reduces n k (t u : Term nat n) : path k t u -> reduces_to nat n t u.
Proof.
  intro H; induction H; [constructor|].
  eapply rtc_trans; [apply Confluence.par_step_rtc_step; exact H|exact IHpath].
Qed.

Theorem bounded_comparison n k (t u N M : Term nat n) d e :
  span k t u -> readN t d=Some N -> readN u e=Some M ->
  exists v p q, path k t v /\ path k u v /\
    nodes v<=tower k (nodes t) /\ nodes v<=tower k (nodes u) /\
    readN v p=Some N /\ readN v q=Some M /\
    expansions p<=expansions d /\ expansions q<=expansions e /\
    code_size (encodeN p)<=(8*nodes v)^(3^expansions d) /\
    code_size (encodeN q)<=(8*nodes v)^(3^expansions e) /\ N=M.
Proof.
  intros [v [PT PU]] ET EU.
  destruct (forward _ _ _ _ _ ET (path_reduces _ _ _ _ PT)) as [p [EP [CP MP]]].
  destruct (forward _ _ _ _ _ EU (path_reduces _ _ _ _ PU)) as [q [EQ [CQ MQ]]].
  pose proof (path_nodes _ _ _ _ PT) as HT; pose proof (path_nodes _ _ _ _ PU) as HU.
  assert (EN : N=M) by (eapply (proj1 script_unique); [exact EP|exact EQ]).
  exists v,p,q; repeat split; assumption.
Qed.

Corollary coherent n k (t u N M : Term nat n) d e :
  span k t u -> readN t d=Some N -> readN u e=Some M -> N=M.
Proof.
  intros H ET EU.
  destruct (bounded_comparison _ _ _ _ _ _ _ _ H ET EU)
    as [v [p [q [P1 [P2 [H1 [H2 [E1 [E2 [C1 [C2 [M1 [M2 EN]]]]]]]]]]]]]; exact EN.
Qed.

Corollary source_coherent n G t u A
  (d : @ExplicitJudgments.ExplicitJudgments.equal n G t u A) N M p q :
  readN t p=Some N -> readN u q=Some M -> N=M.
Proof.
  intros ET EU; apply (coherent n (rounds (CertificateEqualityOperations.CertificateEqualityOperations.compile_equality d))
    t u N M p q); [|exact ET|exact EU].
  apply witnessed_span,CertificateEqualityOperations.CertificateEqualityOperations.compile_equality_witnessed.
Qed.

End ReadbackSpanCoherence.
Print Assumptions ReadbackSpanCoherence.path_reduces.
Print Assumptions ReadbackSpanCoherence.bounded_comparison.
Print Assumptions ReadbackSpanCoherence.coherent.
Print Assumptions ReadbackSpanCoherence.source_coherent.
