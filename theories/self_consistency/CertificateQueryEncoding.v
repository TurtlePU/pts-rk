(** Complete query answers include their actual context and every equality
    witness. The structural focus bounds therefore give bounds on real codes,
    not just on the auxiliary equality-free typing skeleton. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes
  NativeProofCodes CertificateSerialization CertificateMass CertificateMassEncoding
  CertificateRankBounds ExplicitSourceSize PositiveNormalizationSyntaxBounds
  CertificateFocusedClassifier.

Module CertificateQueryEncoding.
Import RankEstimate ContextLookupCodes.ContextLookupCodes NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateMassEncoding.CertificateMassEncoding CertificateRankBounds.CertificateRankBounds
  ExplicitSourceSize.ExplicitSourceSize PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  CertificateFocusedClassifier.CertificateFocusedClassifier.

Lemma step_mass_encoded n (p : StepCode n) : step_mass p<=code_size (encode_step p).
Proof. induction p;cbn [step_mass encode_step code_size];term_code_bounds;lia. Qed.
Lemma equality_mass_encoded n (p : EqualityCode n) : equality_mass p<=code_size (encode_equality p).
Proof.
  induction p;cbn [equality_mass encode_equality code_size];term_code_bounds;try lia.
  pose proof (step_mass_encoded _ s);lia.
Qed.
Theorem certificate_mass_encoded n (p : Certificate n) : certificate_mass p<=code_size (encode_certificate p).
Proof.
  induction p;cbn [certificate_mass encode_certificate code_size];term_code_bounds;try lia.
  pose proof (equality_mass_encoded _ e);lia.
Qed.

Lemma context_scope n (G : Ctx nat n) : n<=context_mass G.
Proof. induction G;cbn [context_mass];lia. Qed.

Theorem context_code_cap n (G : Ctx nat n) : forall R M,
  context_rank G<=R -> context_mass G<=M ->
  code_size (encode_ctx G)<=5*(R+M+1)*(context_mass G+1).
Proof.
  induction G;intros R M HR HM;cbn [context_rank context_mass] in HR,HM|-*;
    cbn [encode_ctx empty_code extend_code code_size].
  - nia.
  - pose proof (context_scope _ G) as HS.
    pose proof (IHG R M ltac:(lia) ltac:(lia)) as HG.
    pose proof (term_code_cap _ t R M ltac:(lia) ltac:(lia)) as HT;nia.
Qed.

Definition encode_answer a := match a with Answer G t r p=>
  Pair (encode_ctx G) (Pair (encode_term t) (Pair (encode_nat r) (encode_certificate p))) end.

Theorem answer_code_cap a R M : answer_rank a<=R -> answer_full_mass a<=M ->
  code_size (encode_answer a)<=64*(R+M+1)*(M+1).
Proof.
  destruct a as [n G t r p];cbn [answer_rank answer_full_mass];intros HR HM.
  pose proof (context_scope _ G) as HS.
  pose proof (context_code_cap _ G R M ltac:(lia) ltac:(lia)) as HG.
  pose proof (term_code_cap _ t R M ltac:(lia) ltac:(lia)) as HT.
  pose proof (certificate_code_cap _ p R M ltac:(lia) ltac:(lia)) as HP.
  pose proof (nat_code_value_bound r) as HN.
  assert (Hr : r<=R) by lia;clear HR.
  set (F:=R+M+1) in *;assert (HF : R+1<=F) by (unfold F;lia);clearbody F.
  cbn [encode_answer code_size];nia.
Qed.

End CertificateQueryEncoding.
Print Assumptions CertificateQueryEncoding.certificate_mass_encoded.
Print Assumptions CertificateQueryEncoding.context_code_cap.
Print Assumptions CertificateQueryEncoding.answer_code_cap.
