(** A shared table absorbs any bounded batch with fixed polynomial overhead.
    Batch length is explicit; an actual producer-query plan must supply it. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import NormalizedHornUniverse NormalizedHornProgramBounds
  NormalizedFactExecution NormalizedProgramExecution NormalizedTableConstruction
  NormalizedBatchExecution NormalizedAssemblyBounds ElementaryTowerEnvelopes.
Module NormalizedBatchBounds.
Import NormalizedBatchExecution.NormalizedBatchExecution
  NormalizedAssemblyBounds.NormalizedAssemblyBounds ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.
Lemma label_in_total F : NormalizedFactExecution.label_budget (NormalizedHornProgramBounds.fact_bound F)
  <=NormalizedTableConstruction.total F.
Proof.
  assert (HL:1<=NormalizedHornUniverse.code_limit F).
  { unfold NormalizedHornUniverse.code_limit;pose proof (Nat.pow_nonzero 2 (6*F+1) ltac:(lia));lia. }
  assert (HP:NormalizedFactExecution.label_budget (NormalizedHornProgramBounds.fact_bound F)
    <=NormalizedProgramExecution.per_rule F)
    by (unfold NormalizedProgramExecution.per_rule,NormalizedProgramExecution.ground_budget;lia).
  assert (HC:NormalizedProgramExecution.per_rule F<=NormalizedProgramExecution.construction_budget F)
    by (unfold NormalizedProgramExecution.construction_budget;nia).
  unfold NormalizedTableConstruction.total,NormalizedTableConstruction.build_budget;lia.
Qed.
Theorem budget_polynomial F N : budget F N<=
  (N+1)*(2*NormalizedTableConstruction.total F+8).
Proof.
  pose proof (label_in_total F) as HL.
  assert (HB:NormalizedTableConstruction.build_budget F<=NormalizedTableConstruction.total F)
    by (unfold NormalizedTableConstruction.total;lia).
  assert (HC:NormalizedTableConstruction.check_budget F<=NormalizedTableConstruction.total F)
    by (unfold NormalizedTableConstruction.total;lia).
  unfold budget,query_budget;nia.
Qed.
Theorem budget_cap F N R h : NormalizedTableConstruction.total F<=cap R h->N<=cap R h->
  budget F N<=cap R (h+16).
Proof.
  intros HF HN;pose (e:=Product (Sum (Input 0) (Constant 1))
    (Sum (Product (Constant 2) (Input 1)) (Constant 8))).
  pose (v:=fun i=>match i with 0=>N|_=>NormalizedTableConstruction.total F end).
  assert (HV:forall i,v i<=cap R h) by (intros [|i];assumption).
  pose proof (cap_expression e R h v HV ltac:(unfold e;cbn [constants];lia)) as HE.
  change ((N+1)*(2*NormalizedTableConstruction.total F+8)<=cap R (h+12)) in HE.
  eapply Nat.le_trans;[apply budget_polynomial|];eapply Nat.le_trans;[exact HE|apply cap_mono;lia].
Qed.
End NormalizedBatchBounds.
Print Assumptions NormalizedBatchBounds.label_in_total.
Print Assumptions NormalizedBatchBounds.budget_polynomial.
Print Assumptions NormalizedBatchBounds.budget_cap.
