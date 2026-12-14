(** The retained typing carrier is initialized from the ACTUAL full-source
    reconstruction/compression/compiler output, in ORIGINAL binary length.
    All its memory descendants share one linear-height tower bound. This is
    not yet a simulation of auxiliary proof output fields. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  ExplicitProofChecker ExplicitRuleCodes ExplicitTranslationExecution ProofBinaryCodec
  CertificateMass CertificateRankBounds CertificateClassifierErasure
  CertificateCacheCorrectness CertificateClassifierGrades CertificateTypingMemory
  PositiveNormalizationMemory PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds
  PositiveNormalizationSuppliedTower ElementaryTowerEnvelopes.

Module CompiledMemoryInitialization.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateRankBounds.CertificateRankBounds
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateClassifierGrades.CertificateClassifierGrades
  CertificateTypingMemory.CertificateTypingMemory
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationSuppliedTower.PositiveNormalizationSuppliedTower
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Definition empty_environment : Fin 0 -> result 0 := fun i=>match i with end.

Section Closed.
Variable c : code.
Variable HC : ExplicitProofChecker.ExplicitProofChecker.check c=true.
Variables t A : Term nat 0.
Variable E : ExplicitProofChecker.ExplicitProofChecker.claim c=
  ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment
    (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Let q := ExplicitTranslationExecution.output c HC 0 ε t A E.
Definition initial_memory := certificate_memory q.

Lemma output_checked : check ε q=true.
Proof. exact (proj1 (ExplicitTranslationExecution.output_checked c HC 0 ε t A E)). Qed.

Theorem binary_normalization p : ProofBinaryCodec.decode p=Some c ->
  memory_normal (memory_rounds (ProofBinaryCodec.bitlength p+4) initial_memory)=true.
Proof.
  intro HD; destruct (ExplicitTranslationExecution.binary_data c HC 0 ε t A E p HD) as [HM [HR HS]].
  fold q in HR; unfold initial_memory.
  replace (ProofBinaryCodec.bitlength p+4) with (S (S (S (S (ProofBinaryCodec.bitlength p))))) by lia.
  apply memory_normalizes with (G:=ε) (H:=empty_environment);
    [constructor|exact output_checked|intro i;inversion i|cbn;lia|exact HR|intro i;inversion i].
Qed.

Theorem binary_descendants p v : ProofBinaryCodec.decode p=Some c ->
  memory_reduces 0 initial_memory v ->
  memory_nodes v<=tower (4*ProofBinaryCodec.bitlength p+13) (ProofBinaryCodec.bitlength p+35).
Proof.
  intros HD HV; set (L:=ProofBinaryCodec.bitlength p).
  destruct (ExplicitTranslationExecution.binary_data c HC 0 ε t A E p HD) as [HM [HR HS]].
  fold q L in HM,HR; unfold initial_memory in HV.
  pose proof (descendant_bound 0 q ε empty_environment (S L) v
    ltac:(constructor) output_checked ltac:(intro i;inversion i)
    ltac:(cbn;lia) HR ltac:(intro i;inversion i) HV) as HB.
  pose (e:=Sum (Product (Constant 8) (Power (Input 0) (Constant 3))) (Constant 2)).
  pose proof (expression_bound e (3*L) (L+32) (fun _=>certificate_mass q)
    ltac:(intro i;exact HM) ltac:(unfold e;cbn [constants];lia)) as HE.
  change (8*certificate_mass q^3+2<=tower (3*L+9) (L+32+3)) in HE.
  replace (L+32+3) with (L+35) in HE by lia.
  eapply Nat.le_trans;[exact HB|].
  eapply Nat.le_trans;[apply tower_monotone;exact HE|].
  rewrite <-tower_composition; replace (S L+3+(3*L+9)) with (4*L+13) by lia;reflexivity.
Qed.

Theorem binary_descendants_two p v : ProofBinaryCodec.decode p=Some c ->
  memory_reduces 0 initial_memory v ->
  memory_nodes v<=tower (5*ProofBinaryCodec.bitlength p+48) 2.
Proof.
  intros HD HV; eapply Nat.le_trans;[exact (binary_descendants _ _ HD HV)|].
  assert (Hexp : forall x,S x<=2^x).
  { intro x;induction x;[cbn;lia|rewrite Nat.pow_succ_r';lia]. }
  assert (Hseed : forall k,k+2<=tower k 2).
  { intro k;induction k;[cbn [tower];lia|].
    cbn [tower];pose proof (Hexp (tower k 2));lia. }
  replace (5*ProofBinaryCodec.bitlength p+48) with
    ((4*ProofBinaryCodec.bitlength p+13)+(ProofBinaryCodec.bitlength p+35)) by lia.
  rewrite (tower_composition (4*ProofBinaryCodec.bitlength p+13) (ProofBinaryCodec.bitlength p+35) 2).
  apply tower_monotone.
  pose proof (Hseed (ProofBinaryCodec.bitlength p+35));lia.
Qed.

Theorem binary_descendants_supplied p v B : ProofBinaryCodec.decode p=Some c ->
  memory_reduces 0 initial_memory v -> length_threshold 5 48<=ProofBinaryCodec.bitlength p ->
  tower (p/2) 2<=B -> memory_nodes v<=B.
Proof.
  intros HD HV HL HB; eapply supplied_tower_bounds with (a:=5) (b:=48)
    (N:=ProofBinaryCodec.bitlength p) (L:=ProofBinaryCodec.bitlength p) (p:=p);
    try eassumption;try reflexivity.
  - eapply Nat.le_trans;[exact (binary_descendants_two _ _ HD HV)|].
    apply tower_height_monotone;unfold cubic_height;cbn [Nat.pow];nia.
  - rewrite <-(ProofBinaryCodec.decode_exact p c HD);apply ProofBinaryCodec.encoded_lower.
Qed.

Theorem binary_descendants_small p v : ProofBinaryCodec.decode p=Some c ->
  memory_reduces 0 initial_memory v -> ProofBinaryCodec.bitlength p<length_threshold 5 48 ->
  memory_nodes v<=tower (cubic_height 5 48 (length_threshold 5 48)) 2.
Proof.
  intros HD HV HL; eapply finite_length_bound with
    (N:=ProofBinaryCodec.bitlength p) (L:=ProofBinaryCodec.bitlength p);
    try eassumption;try reflexivity.
  eapply Nat.le_trans;[exact (binary_descendants_two _ _ HD HV)|].
  apply tower_height_monotone;unfold cubic_height;cbn [Nat.pow];nia.
Qed.

End Closed.
End CompiledMemoryInitialization.
Print Assumptions CompiledMemoryInitialization.binary_normalization.
Print Assumptions CompiledMemoryInitialization.binary_descendants.
Print Assumptions CompiledMemoryInitialization.binary_descendants_two.
Print Assumptions CompiledMemoryInitialization.binary_descendants_supplied.
Print Assumptions CompiledMemoryInitialization.binary_descendants_small.
