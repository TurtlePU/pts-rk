(** Initialize declaration-completed memory from the actual original binary
    compiler output. Completion preserves the native rank allowance and adds
    a fixed elementary overhead to size, not an input-sized tower height. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  ExplicitProofChecker ExplicitRuleCodes ExplicitTranslationExecution ProofBinaryCodec
  CertificateClassifierErasure CertificateCacheCorrectness CertificateClassifierGrades
  CertificateAdequacy CertificateTypingMemory CompiledMemoryInitialization NormalizedNativeProfile
  MemoryContextCompletion MemoryContextSafety MemoryContextBounds
  PositiveNormalizationMemory PositiveNormalizationMemoryBounds
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryConfluence
  PositiveNormalizationSuppliedTower ElementaryTowerEnvelopes.

Module CompletedMemoryInitialization.
Import NativeProofCodes.NativeProofCodes
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateTypingMemory.CertificateTypingMemory
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  MemoryContextCompletion.MemoryContextCompletion
  MemoryContextSafety.MemoryContextSafety
  PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Definition empty_declarations : Fin 0 -> memory 0 := fun i=>match i with end.

Section Closed.
Variable c : code.
Variable HC : ExplicitProofChecker.ExplicitProofChecker.check c=true.
Variables t A : Term nat 0.
Variable E : ExplicitProofChecker.ExplicitProofChecker.claim c=
  ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment
    (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Let q := ExplicitTranslationExecution.output c HC 0 ε t A E.
Let source_memory := CompiledMemoryInitialization.CompiledMemoryInitialization.initial_memory c HC t A E.
Definition initial_memory := complete source_memory empty_declarations.

Theorem binary_normalization p : ProofBinaryCodec.decode p=Some c ->
  memory_normal (memory_rounds (ProofBinaryCodec.bitlength p+4) initial_memory)=true.
Proof.
  intro HD;destruct (ExplicitTranslationExecution.binary_data c HC 0 ε t A E p HD) as [HM [HR HS]].
  assert (HQ : check ε q=true) by
    (exact (proj1 (ExplicitTranslationExecution.output_checked c HC 0 ε t A E))).
  fold q in HR;unfold initial_memory.
  replace (ProofBinaryCodec.bitlength p+4) with (S (S (S (S (ProofBinaryCodec.bitlength p))))) by lia.
  apply NormalizedNativeProfile.NormalizedNativeProfile.rank_safe_memory_normal with (G:=ε) (T:=type q).
  - constructor.
  - rewrite MemoryContextCompletion.MemoryContextCompletion.erasure.
    change (Typing.typ ε (erase (certificate_memory q)) (type q)).
    rewrite (CertificateTypingMemory.CertificateTypingMemory.erasure 0 q ε HQ).
    exact (CertificateAdequacy.certificate_sound _ _ HQ).
  - apply MemoryContextSafety.MemoryContextSafety.safe with (T:=type q);
      [constructor| |intro i;inversion i|].
    + change (Typing.typ ε (erase (certificate_memory q)) (type q)).
      rewrite (CertificateTypingMemory.CertificateTypingMemory.erasure 0 q ε HQ).
      exact (CertificateAdequacy.certificate_sound _ _ HQ).
    + apply memory_safe with (H:=CompiledMemoryInitialization.CompiledMemoryInitialization.empty_environment);
        [constructor|exact HQ|
         intro i;inversion i|cbn;lia|exact HR|intro i;inversion i].
Qed.

Theorem binary_descendants p v : ProofBinaryCodec.decode p=Some c ->
  memory_reduces 0 initial_memory v ->
  memory_nodes v<=tower (6*ProofBinaryCodec.bitlength p+63) 2.
Proof.
  intros HD HV;set (L:=ProofBinaryCodec.bitlength p).
  pose proof (CompiledMemoryInitialization.CompiledMemoryInitialization.binary_descendants_two
    c HC t A E p source_memory HD ltac:(constructor)) as HN;fold L in HN.
  pose proof (MemoryContextBounds.MemoryContextBounds.size _ source_memory empty_declarations 0
    ltac:(intro i;inversion i)) as HCsize.
  change (memory_nodes initial_memory<=1*3^memory_nodes source_memory) in HCsize.
  rewrite Nat.mul_1_l in HCsize.
  pose (e:=Sum (Product (Constant 2) (Power (Constant 3) (Input 0))) (Constant 2)).
  assert (HI : forall i : nat,(fun _ : nat=>memory_nodes source_memory) i<=tower (5*L+48) 3).
  { intro i;eapply Nat.le_trans;[exact HN|apply tower_monotone;lia]. }
  pose proof (expression_bound e (5*L+48) 3 (fun _=>memory_nodes source_memory)
    HI ltac:(unfold e;cbn [constants];lia)) as HE.
  change (2*3^memory_nodes source_memory+2<=tower (5*L+48+9) 6) in HE.
  eapply Nat.le_trans.
  - exact (normal_form_bounds_reduct _ _ _ _ (memory_rounds_reduces _ _ _)
      (binary_normalization _ HD) HV).
  - eapply Nat.le_trans;[apply memory_rounds_nodes|].
    fold L;eapply Nat.le_trans with (m:=tower (L+4) (tower (5*L+48+9) 6)).
    + apply tower_monotone;lia.
    + rewrite <-tower_composition.
      replace (L+4+(5*L+48+9)) with (6*L+61) by lia.
      replace (6*L+63) with ((6*L+61)+2) by lia.
      rewrite (tower_composition (6*L+61) 2 2);apply tower_monotone;change (6<=16);lia.
Qed.

Theorem binary_descendants_supplied p v B : ProofBinaryCodec.decode p=Some c ->
  memory_reduces 0 initial_memory v -> length_threshold 6 63<=ProofBinaryCodec.bitlength p ->
  tower (p/2) 2<=B -> memory_nodes v<=B.
Proof.
  intros HD HV HL HB;eapply supplied_tower_bounds with (a:=6) (b:=63)
    (N:=ProofBinaryCodec.bitlength p) (L:=ProofBinaryCodec.bitlength p) (p:=p);
    try eassumption;try reflexivity.
  - eapply Nat.le_trans;[exact (binary_descendants _ _ HD HV)|].
    apply tower_height_monotone;unfold cubic_height;cbn [Nat.pow];nia.
  - rewrite <-(ProofBinaryCodec.decode_exact p c HD);apply ProofBinaryCodec.encoded_lower.
Qed.

Theorem binary_descendants_small p v : ProofBinaryCodec.decode p=Some c ->
  memory_reduces 0 initial_memory v -> ProofBinaryCodec.bitlength p<length_threshold 6 63 ->
  memory_nodes v<=tower (cubic_height 6 63 (length_threshold 6 63)) 2.
Proof.
  intros HD HV HL;eapply finite_length_bound with
    (N:=ProofBinaryCodec.bitlength p) (L:=ProofBinaryCodec.bitlength p);
    try eassumption;try reflexivity.
  eapply Nat.le_trans;[exact (binary_descendants _ _ HD HV)|].
  apply tower_height_monotone;unfold cubic_height;cbn [Nat.pow];nia.
Qed.
End Closed.
End CompletedMemoryInitialization.
Print Assumptions CompletedMemoryInitialization.binary_normalization.
Print Assumptions CompletedMemoryInitialization.binary_descendants.
Print Assumptions CompletedMemoryInitialization.binary_descendants_supplied.
Print Assumptions CompletedMemoryInitialization.binary_descendants_small.
