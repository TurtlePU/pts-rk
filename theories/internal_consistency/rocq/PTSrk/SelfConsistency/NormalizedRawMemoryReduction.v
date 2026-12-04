(** Actual auxiliary typing witnesses follow the shared-memory reduction
    invariant. A raw beta step normalizes retained metadata after substitution. *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  PositiveNormalizationMemory PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds
  MemoryPruning MemoryFieldCoverage MemoryScopeCoverage MemoryNormalResults
  PositiveNormalizationReadback NormalizationReadbackScripts ReadbackTransport
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeReduction
  NormalizedLeanMemory NormalizedLeanOperations NormalizedLeanSafety NormalizedLeanEnvironments
  NormalizedLeanBudgets NormalizedRawSingleFields MemoryMetadataNormalization MemoryCoreReduction
  NormalizedRawMemory NormalizedRawMemoryEnvironments NormalizedRawMemorySubstitution.
Module NormalizedRawMemoryReduction.
Import NativeProofCodes.NativeProofCodes CertificateAdequacy
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryPruning.MemoryPruning MemoryFieldCoverage.MemoryFieldCoverage MemoryScopeCoverage.MemoryScopeCoverage
  MemoryNormalResults.MemoryNormalResults PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction NormalizedLeanMemory.NormalizedLeanMemory
  NormalizedLeanOperations.NormalizedLeanOperations NormalizedLeanSafety.NormalizedLeanSafety
  NormalizedLeanEnvironments.NormalizedLeanEnvironments NormalizedLeanBudgets.NormalizedLeanBudgets
  NormalizedRawSingleFields.NormalizedRawSingleFields MemoryMetadataNormalization.MemoryMetadataNormalization
  MemoryCoreReduction.MemoryCoreReduction NormalizedRawMemory.NormalizedRawMemory
  NormalizedRawMemoryEnvironments.NormalizedRawMemoryEnvironments
  NormalizedRawMemorySubstitution.NormalizedRawMemorySubstitution.

Theorem beta_coverage n (G:Ctx nat n) Ann body u C V
  (P:typ G (app (lam Ann body) u) C) (Q:typ G (subst body u) V) M:
  cleanup (contract_at nil (raw P)) M ->covers (raw Q) M.
Proof.
  intro HM.
  dependent elimination P as [typ_application G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR EC].
  dependent elimination Pf as [typ_lambda G Ann body A B da aN bN PAnn RAnn PAN PBN HNB Pbody].
  rewrite raw_application,raw_lambda in HM;cbn [contract_at memory_apply] in HM.
  repeat match type of HM with cleanup (Keep ?t ?g) ?m=>
    let T:=fresh "Core" in let G:=fresh "Garbage" in let HC:=fresh "HCore" in
    let HG:=fresh "HGarbage" in let HN:=fresh "HNormal" in
    destruct (keep_inv _ _ _ _ HM) as [T [G [-> [HC [HG HN]]]]];clear HM;rename HC into HM end.
  pose (E:=single_environment_memory _ _ _ _ _ _ _ _ PA Pu PUN
    (type_normal _ _ _ _ Pu) HR (Nat.le_refl a)).
  destruct (input_cleanup _ _ _ _ _ _ _ _ Pbody _ _ _ _ _ (context_of_typ Pu) E) as [N HN].
  pose proof (actual_output _ _ _ _ _ _ _ _ Pbody _ _ _ _ _ (context_of_typ Pu) _ Q N E
    (NormalizedRawMemoryEnvironments.NormalizedRawMemoryEnvironments.single_coverage _ _ _ _ Pu) HN) as HQ.
  change (cleanup (memory_subst (lean Pbody) (lean Pu)) N) in HN.
  pose proof (cleanup_after_substitution _ _ _ _ _ _ (raw_cleanup _ _ _ _ Pbody)
    (raw_cleanup _ _ _ _ Pu) HN) as HN'.
  pose proof (MemoryMetadataNormalization.MemoryMetadataNormalization.unique _ _ _ _ HN' HM) as EM.
  rewrite <-EM;eapply cover_trans;[exact HQ|].
  apply cover_pruned;repeat apply prune_drop;apply MemoryPruning.MemoryPruning.reflexive.
Qed.

Theorem step_coverage_exists n (s:StepCode n):forall (G:Ctx nat n) T
  (P:typ G (step_source s) T) M,cleanup (contract_at (address s) (raw P)) M ->
  exists Q:typ G (step_target s) T,covers (raw Q) M.
Proof.
  induction s as [n Ann body u|n s IH B|n Ann s IH|n s IH body|n Ann s IH|n s IH u|n f s IH];
    intros G T P M HM;pose proof (raw_ready _ _ _ _ P) as HReady.
  - destruct (beta_preserves _ _ _ _ _ _ P) as [Q].
    exists Q;apply (beta_coverage _ _ _ _ _ _ _ P Q M),HM.
  - dependent elimination P as [typ_product G Ann B A da a b PAnn HR PB].
    cbn [step_source] in HM,HReady;rewrite raw_product in HM,HReady;
      cbn [contract_at address] in HM;cbn [ready] in HReady.
    destruct (keep_constant _ _ _ _ (proj2 HReady) HM) as [MC [-> HMC]].
    destruct (pi_inv _ _ _ _ HMC) as [MAnn [MB [-> [HAnn HB]]]].
    rewrite (raw_fixed _ _ _ _ PB _ HB).
    destruct (IH _ _ PAnn _ HAnn) as [PAnn' HC].
    destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ HR
      ltac:(apply rtc_in;exact (step_code_sound s))) as [d [ER EB]].
    exists (typ_product G (step_target s) B A d a b PAnn' ER PB).
    cbn [step_target];rewrite raw_product;apply cover_keep;
      [apply cover_pi;[exact HC|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive]|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive].
  - dependent elimination P as [typ_product G Ann B A da a b PAnn HR PB].
    cbn [step_source] in HM,HReady;rewrite raw_product in HM,HReady;
      cbn [contract_at address] in HM;cbn [ready] in HReady.
    destruct (keep_constant _ _ _ _ (proj2 HReady) HM) as [MC [-> HMC]].
    destruct (pi_inv _ _ _ _ HMC) as [MAnn [MB [-> [HAnn HB]]]].
    rewrite (raw_fixed _ _ _ _ PAnn _ HAnn).
    destruct (IH _ _ PB _ HB) as [PB' HC].
    exists (typ_product G Ann (step_target s) A da a b PAnn HR PB').
    cbn [step_target];rewrite raw_product;apply cover_keep;
      [apply cover_pi;[apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive|exact HC]|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive].
  - dependent elimination P as [typ_lambda G Ann body A B da a b PAnn HR PA PB HNB Pt].
    cbn [step_source] in HM,HReady;rewrite raw_lambda in HM,HReady;
      cbn [contract_at address] in HM;cbn [ready] in HReady.
    destruct (keep_constant _ _ _ _ (proj2 HReady) HM) as [MC [-> HMC]].
    destruct (lam_inv _ _ _ _ HMC) as [MAnn [Mt [-> [HAnn Ht]]]].
    rewrite (raw_fixed _ _ _ _ Pt _ Ht).
    destruct (IH _ _ PAnn _ HAnn) as [PAnn' HC].
    destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ HR
      ltac:(apply rtc_in;exact (step_code_sound s))) as [d [ER EB]].
    exists (typ_lambda G (step_target s) body A B d a b PAnn' ER PA PB HNB Pt).
    cbn [step_target];rewrite raw_lambda;apply cover_keep;
      [apply cover_lam;[exact HC|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive]|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive].
  - dependent elimination P as [typ_lambda G Ann body A B da a b PAnn HR PA PB HNB Pt].
    cbn [step_source] in HM,HReady;rewrite raw_lambda in HM,HReady;
      cbn [contract_at address] in HM;cbn [ready] in HReady.
    destruct (keep_constant _ _ _ _ (proj2 HReady) HM) as [MC [-> HMC]].
    destruct (lam_inv _ _ _ _ HMC) as [MAnn [Mt [-> [HAnn Ht]]]].
    rewrite (raw_fixed _ _ _ _ PAnn _ HAnn).
    destruct (IH _ _ Pt _ Ht) as [Pt' HC].
    exists (typ_lambda G Ann (step_target s) A B da a b PAnn HR PA PB HNB Pt').
    cbn [step_target];rewrite raw_lambda;apply cover_keep;
      [apply cover_lam;[apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive|exact HC]|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive].
  - dependent elimination P as [typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC HR EC].
    cbn [step_source] in HM,HReady;rewrite raw_application in HM,HReady;
      cbn [contract_at address] in HM;cbn [ready] in HReady.
    destruct (keep_constant _ _ _ _ (proj2 HReady) HM) as [MC [-> HMC]].
    destruct (keep_constant _ _ _ _ (proj2 (proj1 HReady)) HMC) as [MA [-> HMA]].
    destruct (app_inv _ _ _ _ HMA) as [Mf [Mu [-> [Hf Hu]]]].
    rewrite (raw_fixed _ _ _ _ PU _ Hu).
    destruct (IH _ _ PF _ Hf) as [PF' HC].
    exists (typ_application G (step_target s) u A B C du U a b dc PF' PU PUN PA PB PC HNC HR EC).
    cbn [step_target];rewrite raw_application;apply cover_keep;
      [apply cover_keep;[apply cover_app;[exact HC|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive]|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive]|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive].
  - dependent elimination P as [typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC HR EC].
    cbn [step_source] in HM,HReady;rewrite raw_application in HM,HReady;
      cbn [contract_at address] in HM;cbn [ready] in HReady.
    destruct (keep_constant _ _ _ _ (proj2 HReady) HM) as [MC [-> HMC]].
    destruct (keep_constant _ _ _ _ (proj2 (proj1 HReady)) HMC) as [MA [-> HMA]].
    destruct (app_inv _ _ _ _ HMA) as [Mf [Mu [-> [Hf Hu]]]].
    rewrite (raw_fixed _ _ _ _ PF _ Hf).
    destruct (IH _ _ PU _ Hu) as [PU' HC].
    destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ HR
      ltac:(apply rtc_in;exact (step_code_sound s))) as [d [ER EB]].
    exists (typ_application G f (step_target s) A B C d U a b dc PF PU' PUN PA PB PC HNC ER EC).
    cbn [step_target];rewrite raw_application;apply cover_keep;
      [apply cover_keep;[apply cover_app;[apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive|exact HC]|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive]|apply MemoryFieldCoverage.MemoryFieldCoverage.reflexive].
Qed.

Theorem step_coverage n (s:StepCode n) (G:Ctx nat n) T U
  (P:typ G (step_source s) T) (Q:typ G (step_target s) U) M:
  cleanup (contract_at (address s) (raw P)) M ->covers (raw Q) M.
Proof.
  intro HM;destruct (step_coverage_exists _ _ _ _ P _ HM) as [Q' HC].
  rewrite (raw_unique _ _ _ _ _ Q Q');exact HC.
Qed.

Theorem raw_reduction_cleanup n (G:Ctx nat n) t T (P:typ G t T) path:
  exists M,cleanup (contract_at path (raw P)) M.
Proof.
  pose proof (NormalizedLeanReadback.NormalizedLeanReadback.lean_normal _ _ _ _ P _ (Nat.le_refl _)) as HN.
  eexists;apply bounded_cleanup;eapply bounded_reduct.
  - eapply bounded_reduct.
    + eapply bounded_normal;[apply memory_rounds_reduces|exact HN|reflexivity].
    + apply MemoryMetadataNormalization.MemoryMetadataNormalization.reduces,raw_cleanup.
  - apply MemoryCoreReduction.MemoryCoreReduction.reduces.
Qed.
Theorem step_code_shared n (s:StepCode n) (G:Ctx nat n) T U
  (P:typ G (step_source s) T) (Q:typ G (step_target s) U) B:
  shared (raw P) B ->shared (raw Q) B.
Proof.
  intro HB;destruct (raw_reduction_cleanup _ _ _ _ P (address s)) as [M HM].
  eapply covered_shared;[apply (step_coverage _ _ _ _ _ P Q M),HM|].
  eapply cleaned_shared;[exact HM|apply at_shared,HB].
Qed.
Theorem original_step_shared n t u:step nat n t u ->forall (G:Ctx nat n) T U
  (P:typ G t T) (Q:typ G u U) B,shared (raw P) B ->shared (raw Q) B.
Proof.
  intro H;destruct (step_code_complete _ _ H) as [s [<- <-]].
  intros;eapply (step_code_shared _ s);eassumption.
Qed.
Theorem original_steps_shared n t u:reduces_to nat n t u ->forall (G:Ctx nat n) T U
  (P:typ G t T) (Q:typ G u U) B,shared (raw P) B ->shared (raw Q) B.
Proof.
  intro H;induction H;intros G T U P Q B HB.
  - rewrite (raw_unique _ _ _ _ _ Q P);exact HB.
  - destruct (step_preserves _ _ _ H _ _ P) as [P'].
    apply (IHRTC _ _ _ P' Q B);eapply original_step_shared;[exact H|exact HB].
Qed.
Theorem reduct_fields n (G:Ctx nat n) t T (P:typ G t T) u U (Q:typ G u U) B:
  Bounded (lean P) B ->reduces_to nat n t u ->fields (lean Q)<=B.
Proof.
  intros HB HR;rewrite <-raw_fields;apply fields_bounded.
  apply (original_steps_shared _ _ _ HR _ _ _ P Q B),initial.
  eapply bounded_reduct;[exact HB|apply MemoryMetadataNormalization.MemoryMetadataNormalization.reduces,raw_cleanup].
Qed.
Theorem reduct_scopes n (G:Ctx nat n) t T (P:typ G t T) u U (Q:typ G u U) B:
  Bounded (lean P) B ->reduces_to nat n t u ->scopes (lean Q)<=n+B.
Proof.
  intros HB HR;rewrite <-raw_scopes;apply scopes_bounded.
  apply (original_steps_shared _ _ _ HR _ _ _ P Q B),initial.
  eapply bounded_reduct;[exact HB|apply MemoryMetadataNormalization.MemoryMetadataNormalization.reduces,raw_cleanup].
Qed.

End NormalizedRawMemoryReduction.
Print Assumptions NormalizedRawMemoryReduction.beta_coverage.
Print Assumptions NormalizedRawMemoryReduction.step_coverage.
Print Assumptions NormalizedRawMemoryReduction.original_steps_shared.
Print Assumptions NormalizedRawMemoryReduction.reduct_fields.
Print Assumptions NormalizedRawMemoryReduction.reduct_scopes.
