(** Joint initialization of the actual compiler's retained spans and depths.
    The binary corollary uses the original accepted input, before compression. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes StructuralCodes
  ExplicitJudgments ExplicitSourceSize ExplicitSourceCompression ExplicitCompressedSize
  ExplicitCertificateCompiler ExplicitCompressedCompiler ProofBinaryCodec
  CertificatePackets CertificateClassifierErasure CertificateClassifierBounds
  CertificateSpanBudget CertificateSpanPackets ExplicitCompilerSpans ExplicitCompilerDepth.

Module ExplicitCompilerInitialization.
Import NativeProofCodes.NativeProofCodes ExplicitJudgments.ExplicitJudgments
  ExplicitSourceSize.ExplicitSourceSize ExplicitSourceCompression.ExplicitSourceCompression
  ExplicitCompressedSize.ExplicitCompressedSize
  ExplicitCertificateCompiler.ExplicitCertificateCompiler
  ExplicitCompressedCompiler.ExplicitCompressedCompiler CertificatePackets.CertificatePackets
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds CertificateSpanBudget.CertificateSpanBudget
  CertificateSpanPackets.CertificateSpanPackets ExplicitCompilerSpans.ExplicitCompilerSpans
  ExplicitCompilerDepth.ExplicitCompilerDepth.

Theorem typing_initialization n G t A (d : @typ n G t A) L :
  typing_size d <= L ->
  typing_supported (compile_typing d) (2*L*L) /\
  typing_depth (compile_typing d) (3*L).
Proof.
  intro HL.
  destruct (proj1 (proj2 compiler_supported) _ _ _ _ d L HL) as [HC [HP HA]].
  destruct (proj1 (proj2 compiler_depth) _ _ _ _ d) as [DC [DP DA]].
  split.
  - split; [intros i; eapply budget_mono; [apply HC | nia] |].
    split; eapply budget_mono; [exact HP | nia | exact HA | nia].
  - split; [intros i; eapply Nat.le_trans; [apply DC | lia] |].
    split; eapply Nat.le_trans; [exact DP | lia | exact DA | lia].
Qed.

Theorem initial_reconstruction n G t A (d : @typ n G t A) L :
  typing_size d <= L ->
  let p := raw (term_certificate (snd (compile_typing d))) in
  let H := environment (fst (compile_typing d)) in
  supported (snd (execute p G H)) (2*L*L*(3*L+1)) /\
  height (snd (execute p G H)) <= 3*L+9*L*L.
Proof.
  intros HL p H.
  destruct (typing_initialization _ _ _ _ d L HL) as [[HC [HP HA]] [DC [DP DA]]].
  change (supported p (2*L*L)) in HP.
  change (height p <= 3*L) in DP.
  split.
  - eapply supported_mono.
    + apply execute_supported with (R := 2*L*L) (Q := 2*L*L).
      * exact HP.
      * exact HC.
      * lia.
    + pose proof (Nat.mul_le_mono_l (height p) (3*L) (2*L*L) DP); nia.
  - eapply Nat.le_trans.
    + apply execute_height with (E := 3*L); [exact DP | exact DC].
    + pose proof (Nat.mul_le_mono _ _ _ _ DP DP); nia.
Qed.

Theorem binary_initialization p c HC n G t A E :
  ProofBinaryCodec.decode p = Some c ->
  let d := compress_typing (accepted_derivation c HC n G t A E) in
  let L := ProofBinaryCodec.bitlength p in
  typing_supported (compile_typing d) (2*L*L) /\
  typing_depth (compile_typing d) (3*L).
Proof.
  intros HD d L; apply typing_initialization; unfold d, compress_typing.
  rewrite (proj1 (proj2 compressed_size)).
  eapply Nat.le_trans; [apply accepted_size |].
  pose proof (proj1 (ProofBinaryCodec.decoded_size p c HD)); unfold L; lia.
Qed.

Corollary binary_translation p c HC n G t A E :
  ProofBinaryCodec.decode p = Some c ->
  supported (translation c HC n G t A E)
    (2*ProofBinaryCodec.bitlength p*ProofBinaryCodec.bitlength p) /\
  height (translation c HC n G t A E) <= 3*ProofBinaryCodec.bitlength p.
Proof.
  intro HD; destruct (binary_initialization p c HC n G t A E HD)
    as [[_ [HP _]] [_ [DP _]]]; split; assumption.
Qed.

End ExplicitCompilerInitialization.
Print Assumptions ExplicitCompilerInitialization.typing_initialization.
Print Assumptions ExplicitCompilerInitialization.initial_reconstruction.
Print Assumptions ExplicitCompilerInitialization.binary_initialization.
Print Assumptions ExplicitCompilerInitialization.binary_translation.
