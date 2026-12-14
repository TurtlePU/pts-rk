(** Original beta-chain budgets for the actual term fields retained by a
    binary proof. A metadata component can have a different binder scope
    from its parent. Sharing may duplicate components without changing the
    profile of any individual field. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  ExplicitProofChecker ExplicitRuleCodes ProofBinaryCodec CertificatePackets CertificateEqualityOperations
  CertificateTypingMemory CertificateBetaTransport CertificateConvertedBetaMemory MemoryContextCompletion
  PositiveNormalizationMemory PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryLifting PositiveNormalizationReductionProfile
  PositiveNormalizationCertificateHeight MemoryPruning MemoryFieldCoverage
  NormalizedLeanBudgets MemoryCoreReduction CompletedMemoryInitialization.

Module OriginalMemoryWorkerProfile.
Import NativeProofCodes.NativeProofCodes CertificatePackets.CertificatePackets
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryLifting.PositiveNormalizationMemoryLifting
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  PositiveNormalizationCertificateHeight.PositiveNormalizationCertificateHeight
  NormalizedLeanBudgets.NormalizedLeanBudgets MemoryCoreReduction.MemoryCoreReduction
  MemoryPruning.MemoryPruning MemoryFieldCoverage.MemoryFieldCoverage.

Fixpoint profiled {n} (m : memory n) (B : nat) : Prop :=
  match m with
  | MSort _ | MVar _ => Profile (erase m) B B
  | MPi a b | MLam a b | MApp a b =>
      Profile (erase m) B B /\ profiled a B /\ profiled b B
  | Keep t g => profiled t B /\ profiled g B
  end.

Lemma root_profile n (m : memory n) B : profiled m B -> Profile (erase m) B B.
Proof. induction m; cbn [profiled erase] in *; tauto. Qed.

Lemma bounded_profile n (m : memory n) B : Bounded m B -> Profile (erase m) B B.
Proof.
  intros HB k u HS.
  destruct (original_walk_memory_bound _ _ _ _ m HS eq_refl) as [v [E [HK HR]]].
  pose proof (HB v HR); pose proof (erase_nodes n v); rewrite <- E; split; lia.
Qed.

Lemma bounded_fields n (m : memory n) B : Bounded m B -> profiled m B.
Proof.
  induction m; intro HB; cbn [profiled]; try solve [apply bounded_profile, HB].
  - destruct (bounded_pi _ _ _ _ HB); auto using bounded_profile.
  - destruct (bounded_lam _ _ _ _ HB); auto using bounded_profile.
  - destruct (bounded_app _ _ _ _ HB); auto using bounded_profile.
  - destruct (bounded_keep _ _ _ _ HB); auto.
Qed.

Lemma pruned_fields n (m M : memory n) B : pruning m M -> profiled M B -> profiled m B.
Proof.
  intro H; induction H; cbn [profiled erase] in *.
  all: repeat match goal with P : pruning _ _ |- _ =>
    pose proof (MemoryPruning.MemoryPruning.erasure _ _ _ P); clear P end.
  all: intuition; repeat match goal with E : erase ?x = _ |- context [erase ?x] =>
    rewrite E end; assumption.
Qed.

Lemma covered_fields n (m M : memory n) B : covers m M -> profiled M B -> profiled m B.
Proof.
  intro H; induction H; [apply pruned_fields, H| | | | | | | | |];
    cbn [profiled erase] in *.
  all: repeat match goal with P : covers _ _ |- _ =>
    pose proof (MemoryFieldCoverage.MemoryFieldCoverage.erasure _ _ _ P); clear P end.
  all: intuition; repeat match goal with E : erase ?x = _ |- context [erase ?x] =>
    rewrite E end; assumption.
Qed.

Theorem shared_fields n (m : memory n) B : shared m B -> profiled m B.
Proof. intros [M [HB HC]]; eapply covered_fields; [exact HC|apply bounded_fields, HB]. Qed.

Section Binary.
Variable c : code.
Variable HC : ExplicitProofChecker.ExplicitProofChecker.check c=true.
Variables t A : Term nat 0.
Variable E : ExplicitProofChecker.ExplicitProofChecker.claim c=
    ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment
      (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Let source := CompletedMemoryInitialization.CompletedMemoryInitialization.initial_memory c HC t A E.

Theorem binary_shared p m : ProofBinaryCodec.decode p=Some c ->
  RTC transition source m -> shared m (tower (6*ProofBinaryCodec.bitlength p+63) 2).
Proof.
  intros HD HR; eapply repeated_shared; [exact HR|].
  apply initial; intros v HV.
  exact (CompletedMemoryInitialization.CompletedMemoryInitialization.binary_descendants
    c HC t A E p v HD HV).
Qed.

Corollary binary_fields p m : ProofBinaryCodec.decode p=Some c ->
  RTC transition source m -> profiled m (tower (6*ProofBinaryCodec.bitlength p+63) 2).
Proof. intros HD HR; apply shared_fields; exact (binary_shared p m HD HR). Qed.
End Binary.

Lemma packet_profiles n G t A (P : @CertificateFor n G t A) H B :
  profiled (CertificateConvertedBetaMemory.CertificateConvertedBetaMemory.retained (raw P) H) B ->
  Profile t B B /\ Profile A B B.
Proof.
  intro HP; destruct (raw_checked P) as [HC [Et EA]].
  pose proof (root_profile _ _ _ HP) as HT.
  unfold CertificateConvertedBetaMemory.CertificateConvertedBetaMemory.retained in *.
  rewrite MemoryContextCompletion.MemoryContextCompletion.erasure,
    (CertificateTypingMemory.CertificateTypingMemory.erasure _ _ _ HC), Et in HT.
  split; [exact HT|].
  assert (HA : profiled (MemoryContextCompletion.MemoryContextCompletion.complete
    (embed (type (raw P))) H) B).
  { destruct (raw P); exact (proj2 HP). }
  pose proof (root_profile _ _ _ HA) as HU.
  now rewrite MemoryContextCompletion.MemoryContextCompletion.erasure, erase_embed, EA in HU.
Qed.

(** These are the fields of the literal six-rule application certificate.
    In particular its function carries the product whose codomain lives
    under a binder, and its result carries the instantiated codomain. *)
Theorem application_profiles n G f u A C
  (F : @CertificateFor n G f (Π A C)) (U : CertificateFor G u A) H B :
  profiled (CertificateConvertedBetaMemory.CertificateConvertedBetaMemory.retained
    (raw (application_certificate F U)) H) B ->
  Profile (app f u) B B /\ Profile f B B /\ Profile u B B /\
  Profile A B B /\ Profile C B B /\ Profile (subst C u) B B.
Proof.
  intro HP; destruct (packet_profiles _ _ _ _ (application_certificate F U) H B HP)
    as [Happ HC].
  destruct (profile_app_parts _ _ _ _ _ Happ) as [HF HU].
  pose proof (proj1 (proj2 (proj1 HP))) as HFun.
  destruct (packet_profiles _ _ _ _ F H B HFun) as [_ HProd].
  destruct (profile_pi_parts _ _ _ _ _ HProd); auto 8.
Qed.

Section ConvertedBeta.
Import CertificateEqualityOperations.CertificateEqualityOperations
  CertificateConvertedBetaMemory.CertificateConvertedBetaMemory
  CertificateBetaTransport.CertificateBetaTransport.
Context {n : nat} {G : Ctx nat n} {Ann : Term nat n} {a : nat}
  {body C : Term nat (S n)} {u A T : Term nat n} {r : nat}.
Variable PA : @CertificateFor n G Ann (𝓤 a).
Variable PB : CertificateFor (G & Ann) body C.
Variable PU : CertificateFor G u A.
Variable PC : CertificateFor G T (𝓤 r).
Variables d e : EqualityCode n.
Variable HD : witnessed d A Ann.
Variable HE : witnessed e (subst C u) T.
Variable H : Fin n -> memory n.

Let argument := conversion_certificate PU PA d HD.
Let application := application_certificate (lambda_certificate PA PB) argument.
Let source := conversion_certificate application PC e HE.
Let result := beta_packet PA PB PU PC d HD e HE.

(** The marked redex comes from the checked application and the actual two
    conversions. The memory for contraction forgets only redundant copies
    of the attached types and of the argument's conversion payload. *)
Lemma redex_pruned : pruning (input_memory PA PB PU PC H) (retained (raw source) H).
Proof.
  apply prune_keep; [apply prune_keep|apply MemoryPruning.MemoryPruning.reflexive];
    [|apply MemoryPruning.MemoryPruning.reflexive].
  apply prune_drop, prune_app.
  - apply prune_drop, MemoryPruning.MemoryPruning.reflexive.
  - apply prune_drop, prune_drop, MemoryPruning.MemoryPruning.reflexive.
Qed.

Theorem converted_beta_shared B :
  shared (retained (raw source) H) B -> shared (retained (raw result) H) B.
Proof.
  intro HB; eapply covered_shared; [apply cover_pruned, beta_tracked|].
  change (shared (contract_at nil (input_memory PA PB PU PC H)) B).
  apply at_shared; eapply covered_shared; [apply cover_pruned, redex_pruned|exact HB].
Qed.

(** Both raw substitutions are genuine fields of the result. The subject
    and the body's classifier can therefore start independent worker calls
    at the same original ceiling, including after an argument conversion. *)
Corollary converted_beta_profiles B : shared (retained (raw source) H) B ->
  profiled (retained (raw result) H) B /\
  Profile (subst body u) B B /\ Profile (subst C u) B B /\ Profile T B B.
Proof.
  intro HB; pose proof (shared_fields _ _ _ (converted_beta_shared _ HB)) as HP.
  destruct (packet_profiles _ _ _ _ result H B HP) as [_ HT].
  pose proof (proj1 (proj1 HP)) as HS.
  destruct (packet_profiles _ _ _ _ (substitution_certificate PB argument) H B HS)
    as [Hbody HC].
  auto.
Qed.
End ConvertedBeta.

End OriginalMemoryWorkerProfile.
Print Assumptions OriginalMemoryWorkerProfile.binary_fields.
Print Assumptions OriginalMemoryWorkerProfile.packet_profiles.
Print Assumptions OriginalMemoryWorkerProfile.application_profiles.
Print Assumptions OriginalMemoryWorkerProfile.converted_beta_shared.
Print Assumptions OriginalMemoryWorkerProfile.converted_beta_profiles.
