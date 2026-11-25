(** From complete auxiliary field/scope/grade maxima to actual memory and
    accepted finite tables. The tower height depends on the grade bound,
    never on the expanded auxiliary proof depth. Enumeration work is separate. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationMemory
  NormalizedTypeJudgments NormalizedTypingMemory NormalizedGradeSupport NormalizedScopeFields
  NormalizedHornRules NormalizedHornUniverse NormalizedHornMemoryBounds
  NormalizedHornFieldBounds NormalizedBoundedHornCoverage
  FiniteHornExecution FiniteHornTables ElementaryTowerEnvelopes.
Module NormalizedHornCompleteResources.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedGradeSupport.NormalizedGradeSupport NormalizedScopeFields.NormalizedScopeFields
  NormalizedHornRules.NormalizedHornRules NormalizedHornUniverse.NormalizedHornUniverse
  NormalizedHornMemoryBounds.NormalizedHornMemoryBounds
  NormalizedHornFieldBounds.NormalizedHornFieldBounds
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Definition field_code_budget R K F:=local_budget R K F (profile_cap R F).

Theorem actual_memory n (G:Ctx nat n) t T (P:typ G t T) R K F :
  typ_supported R P -> typing_scopes P<=K -> typing_fields P<=F ->
  memory_nodes (typing_memory P)<=memory_bound (field_code_budget R K F).
Proof.
  intros HR HK HF;apply actual_typing_memory.
  exact (proj2 NormalizedBoundedHornCoverage.NormalizedBoundedHornCoverage.complete
    _ _ _ _ P R K F HR HK HF).
Qed.
Theorem actual_context n (G:Ctx nat n) (W:wf G) R K F :
  wf_supported R W -> context_scopes W<=K -> context_fields W<=F ->
  memory_nodes (context_memory W)<=memory_bound (field_code_budget R K F).
Proof.
  intros HR HK HF;apply actual_context_memory.
  exact (proj1 NormalizedBoundedHornCoverage.NormalizedBoundedHornCoverage.complete
    _ _ W R K F HR HK HF).
Qed.
Theorem actual_table n (G:Ctx nat n) t T (P:typ G t T) R K F :
  typ_supported R P -> typing_scopes P<=K -> typing_fields P<=F ->
  FiniteHornTables.accepts (program (universe (field_code_budget R K F)))
    (FiniteHornTables.encode_table (fst (FiniteHornExecution.run
      (program (universe (field_code_budget R K F)))))) (label (typing G t T))=true.
Proof.
  intros HR HK HF;apply bounded_complete.
  exact (proj2 NormalizedBoundedHornCoverage.NormalizedBoundedHornCoverage.complete
    _ _ _ _ P R K F HR HK HF).
Qed.

Definition seed_expression:=Sum (Product (Constant 2) (Product (Input 0) (Input 0))) (Constant 2).
Lemma profile_tower R F h seed : 2<=seed -> F<=tower h seed ->
  profile_cap R F<=tower (h+S R+12) (seed+4).
Proof.
  intros HC HF.
  pose proof (expression_bound seed_expression h seed (fun _=>F)
    (fun _=>HF) ltac:(cbn [seed_expression constants];lia)) as HB.
  change (2*(F*F)+2<=tower (h+3*depth seed_expression) (seed+depth seed_expression)) in HB.
  assert (HBase:2*(F*F)+2<=tower (h+12) (seed+4)).
  { eapply Nat.le_trans;[exact HB|].
    change (tower (h+3*depth seed_expression) (seed+depth seed_expression)<=tower (h+3*4) (seed+4)).
    apply envelope_mono;cbn [seed_expression depth];lia. }
  unfold profile_cap;eapply Nat.le_trans;[apply tower_monotone,HBase|].
  rewrite <-tower_composition;replace (S R+(h+12)) with (h+S R+12) by lia;reflexivity.
Qed.

Definition term_expression:=Product (Product (Constant 3)
  (Sum (Sum (Sum (Input 0) (Input 1)) (Input 2)) (Constant 1))) (Input 2).
Definition context_expression:=Sum (Constant 1) (Product (Input 1) (Sum (Constant 3) term_expression)).
Definition script_expression:=Power (Product (Constant 8) (Input 3)) (Power (Constant 3) (Input 3)).
Definition local_expression:=Sum
  (Product (Constant 128) (Power
    (Sum (Sum (Sum (Input 0) (Sum (Input 1) script_expression)) (Input 3)) (Constant 1))
    (Constant 2)))
  (Product (Constant 32) (Sum (Sum (Sum (Sum (Sum (Input 0) (Input 1)) term_expression)
    context_expression) script_expression) (Constant 10))).
Lemma local_tower R K F H h seed : 128<=seed ->
  R<=tower h seed -> K<=tower h seed -> F<=tower h seed -> H<=tower h seed ->
  local_budget R K F H<=tower (h+96) (seed+32).
Proof.
  intros HC HR HK HF HH.
  pose (v:=fun i=>match i with 0=>R|1=>K|2=>F|_=>H end).
  assert (HI:forall i,v i<=tower h seed) by (intros [|[|[|i]]];assumption).
  assert (HE:constants local_expression<=seed).
  { eapply Nat.le_trans with (m:=128);[vm_compute;lia|exact HC]. }
  pose proof (expression_bound local_expression h seed v HI HE) as HB.
  change (local_budget R K F H<=tower (h+3*depth local_expression) (seed+depth local_expression)) in HB.
  eapply Nat.le_trans;[exact HB|].
  change (tower (h+3*depth local_expression) (seed+depth local_expression)<=tower (h+3*32) (seed+32)).
  apply envelope_mono;vm_compute;lia.
Qed.

Theorem code_tower R K F h seed : 128<=seed ->
  R<=tower h seed -> K<=tower h seed -> F<=tower h seed ->
  field_code_budget R K F<=tower (h+S R+108) (seed+36).
Proof.
  intros HC HR HK HF.
  assert (HE:tower h seed<=tower (h+S R+12) (seed+4)).
  { eapply Nat.le_trans with (m:=tower h (seed+4));
      [apply tower_monotone;lia|apply tower_height_monotone;lia]. }
  pose proof (profile_tower R F h seed ltac:(lia) HF) as HH.
  unfold field_code_budget.
  pose proof (local_tower R K F (profile_cap R F) (h+S R+12) (seed+4)
    ltac:(lia) (Nat.le_trans _ _ _ HR HE) (Nat.le_trans _ _ _ HK HE) (Nat.le_trans _ _ _ HF HE) HH) as H.
  replace (h+S R+12+96) with (h+S R+108) in H by lia.
  replace (seed+4+32) with (seed+36) in H by lia;exact H.
Qed.

Corollary actual_memory_tower n (G:Ctx nat n) t T (P:typ G t T) R K F h seed :
  typ_supported R P -> typing_scopes P<=K -> typing_fields P<=F ->
  128<=seed -> R<=tower h seed -> K<=tower h seed -> F<=tower h seed ->
  memory_nodes (typing_memory P)<=tower (h+R+200) (seed+64).
Proof.
  intros HP HK HF HC HR HK' HF'.
  eapply Nat.le_trans;[exact (actual_memory _ _ _ _ P R K F HP HK HF)|].
  eapply Nat.le_trans;[exact (memory_tower _ (h+S R+108) (seed+36)
    ltac:(lia) (code_tower R K F h seed HC HR HK' HF'))|].
  eapply Nat.le_trans with (m:=tower (h+S R+108+48) (seed+64));
    [apply tower_monotone;lia|apply tower_height_monotone;lia].
Qed.
End NormalizedHornCompleteResources.
Print Assumptions NormalizedHornCompleteResources.actual_memory.
Print Assumptions NormalizedHornCompleteResources.actual_context.
Print Assumptions NormalizedHornCompleteResources.actual_table.
Print Assumptions NormalizedHornCompleteResources.profile_tower.
Print Assumptions NormalizedHornCompleteResources.local_tower.
Print Assumptions NormalizedHornCompleteResources.code_tower.
Print Assumptions NormalizedHornCompleteResources.actual_memory_tower.
