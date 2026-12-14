(** The actual accepted-source reconstruction/compression/compiler pipeline.
    Its structural output and subject bounds use the ORIGINAL binary input.
    These estimates are not an execution-cost or arithmetic-trace theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  ExplicitJudgments ExplicitRuleCodes ExplicitProofChecker ExplicitProofReconstruction
  ExplicitSourceRoundtrip ExplicitSourceCompression ExplicitSourceSize ExplicitCompressedSize
  ExplicitCertificateCompiler ExplicitCompilerMass CertificateMass SortRenaming RankCompression
  ProofBinaryCodec ExplicitBinaryProofs.

Module ExplicitCompressedCompiler.
Import ExplicitJudgments.ExplicitJudgments ExplicitRuleCodes.ExplicitRuleCodes
  ExplicitProofChecker.ExplicitProofChecker ExplicitProofReconstruction.ExplicitProofReconstruction
  ExplicitSourceRoundtrip.ExplicitSourceRoundtrip ExplicitSourceCompression.ExplicitSourceCompression
  ExplicitSourceSize.ExplicitSourceSize ExplicitCompressedSize.ExplicitCompressedSize
  ExplicitCertificateCompiler.ExplicitCertificateCompiler ExplicitCompilerMass.ExplicitCompilerMass
  CertificateMass.CertificateMass.

Lemma context_scope_mass n (G : Ctx nat n) : n <= context_mass G.
Proof. induction G; cbn [context_mass]; lia. Qed.
Lemma typing_fields n G t A (d : @typ n G t A) :
  1+context_mass G+nodes t+nodes A <= typing_size d.
Proof.
  destruct d; cbn [typing_size]; unfold local_mass;
    cbn [judgment_mass instance_mass conclusion nodes]; lia.
Qed.
Lemma index_scope n (i : Fin n) : indexSize i <= n.
Proof. induction i; cbn [indexSize]; lia. Qed.
Lemma relabel_encoding_nodes rho R (HR : forall r, rho r <= R) n (t : Term nat n) :
  encodingSize (relabel rho t) <= (R+n+nodes t+1)*nodes t.
Proof.
  induction t; cbn [relabel encodingSize nodes]; try nia.
  - match goal with |- context [rho ?r] => pose proof (HR r) end; nia.
  - match goal with i : Fin _ |- _ => pose proof (index_scope _ i) end; nia.
Qed.

Section Accepted.
Variable c : code.
Variable HC : check c = true.
Variable n : nat.
Variable G : Ctx nat n.
Variables t A : Term nat n.
Variable E : claim c = encode_judgment (TypingJudgment G t A).

Definition accepted_derivation : typ G t A :=
  recover_claim (claim c) (TypingJudgment G t A) (recover c HC) E.
Definition source_rho := compress (typing_support accepted_derivation).
Definition translation := compile (compress_typing accepted_derivation).

Theorem accepted_quote : quote_typing accepted_derivation = c.
Proof.
  change (quote_derivation (TypingJudgment G t A) accepted_derivation = c).
  unfold accepted_derivation; rewrite claim_quote; apply reconstruction_quote.
Qed.
Theorem accepted_size : typing_size accepted_derivation <= code_size c.
Proof.
  rewrite <- accepted_quote; apply (proj1 (proj2 quoted_size)).
Qed.
Theorem accepted_support : length (typing_support accepted_derivation) <= code_size c.
Proof.
  rewrite <- accepted_quote; apply (proj1 (proj2 support_quoted_bound)).
Qed.
Theorem original_rank_support r : source_rho r <= code_size c.
Proof. eapply Nat.le_trans; [apply compress_bound|apply accepted_support]. Qed.

Theorem translation_checked :
  NativeProofCodes.NativeProofCodes.check (relabel_context source_rho G) translation = true /\
  NativeProofCodes.NativeProofCodes.matches translation (relabel source_rho t) (relabel source_rho A).
Proof. apply compiled_checked. Qed.

Theorem translation_structural_bound :
  certificate_mass translation <= tower (3*code_size c) (code_size c+32).
Proof.
  unfold translation; apply compiled_data_tower.
  unfold compress_typing; rewrite (proj1 (proj2 compressed_size)); apply accepted_size.
Qed.

Theorem translation_subject_bound :
  encodingSize (NativeProofCodes.NativeProofCodes.subject translation) <= 4*(S(code_size c))^2.
Proof.
  destruct translation_checked as [_ [HS HT]]; rewrite HS.
  pose proof (relabel_encoding_nodes source_rho (code_size c) original_rank_support _ t) as H.
  pose proof (typing_fields _ _ _ _ accepted_derivation) as HF.
  pose proof (context_scope_mass _ G) as HG; pose proof accepted_size as HD.
  unfold Rank.RankEstimate.Syn in *; eapply Nat.le_trans; [exact H|cbn [Nat.pow];nia].
Qed.

Theorem binary_structural_bound p : ProofBinaryCodec.decode p = Some c ->
  certificate_mass translation <=
    tower (3*ProofBinaryCodec.bitlength p) (ProofBinaryCodec.bitlength p+32).
Proof.
  intro HD; pose proof (proj1 (ProofBinaryCodec.decoded_size p c HD)) as HB.
  eapply Nat.le_trans; [apply translation_structural_bound|].
  eapply Nat.le_trans; [apply tower_monotone|apply tower_height_monotone];lia.
Qed.
Theorem binary_subject_bound p : ProofBinaryCodec.decode p = Some c ->
  encodingSize (NativeProofCodes.NativeProofCodes.subject translation) <=
    4*(S(ProofBinaryCodec.bitlength p))^2.
Proof.
  intro HD; pose proof (proj1 (ProofBinaryCodec.decoded_size p c HD)) as HB.
  eapply Nat.le_trans; [apply translation_subject_bound|].
  apply Nat.mul_le_mono_l, Nat.pow_le_mono_l;lia.
Qed.
End Accepted.

End ExplicitCompressedCompiler.
Print Assumptions ExplicitCompressedCompiler.translation_checked.
Print Assumptions ExplicitCompressedCompiler.original_rank_support.
Print Assumptions ExplicitCompressedCompiler.binary_structural_bound.
Print Assumptions ExplicitCompressedCompiler.binary_subject_bound.
