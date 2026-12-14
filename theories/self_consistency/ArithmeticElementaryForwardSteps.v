(** Internally construct and eliminate the two relative NormalStep tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope ArithmeticStandardBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardInitial ArithmeticFixedForwardIteration ArithmeticFixedForwardInvariant ArithmeticFixedHistoryBudget ArithmeticFixedHistorySyntax ArithmeticFixedHistoryReadback ArithmeticFixedHistoryInitial ArithmeticFixedStandardReadback ArithmeticStandardRecoveryCapacity ArithmeticTermTowerBounds ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticDomainDeductions ArithmeticSuccessorDeductions ArithmeticClauseAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryForwardSyntax ArithmeticElementaryForwardModels ArithmeticStandardChainSyntax ArithmeticNormalStepProgram ArithmeticFixedForwardSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryForwardBridge.
Module ArithmeticElementaryForwardSteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticClauseAssignments.ArithmeticClauseAssignments.

Import ArithmeticElementaryForwardSyntax.ArithmeticElementaryForwardSyntax ArithmeticElementaryForwardModels.ArithmeticElementaryForwardModels.

Lemma history_step_shift f N Q :
 ArithmeticNormalStepProgram.model (shift_term (history_carrier f)) N (shift_term (Succ (history_carrier f))) Q=
 ArithmeticNormalStepProgram.model (history_carrier (fun z=>shift_term (f z))) N (Succ (history_carrier (fun z=>shift_term (f z)))) Q.
Proof. unfold shift_term;cbn [rename_term];rewrite !history_carrier_rename;reflexivity. Qed.
Lemma forward_step_shift f N Q :
 ArithmeticNormalStepProgram.model (shift_term (steps f)) N (shift_term (Succ (steps f))) Q=
 ArithmeticNormalStepProgram.model (steps (fun z=>shift_term (f z))) N (Succ (steps (fun z=>shift_term (f z)))) Q.
Proof. unfold shift_term;cbn [rename_term];rewrite !steps_rename;reflexivity. Qed.
Definition with_forward_steps G f g (HB:derives G (base f g))
 (HQ:derives G (ArithmeticNormalStepProgram.model (steps f) (g 5) (Succ (steps f)) (g 13)))
 (HI:derives G (inputs f)) (HD:derives G (destination f)) : derives G (result f).
Proof.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite base_rename in PB.
 pose proof (renaming _ _ Datatypes.S HQ) as PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ;cbn [rename_term] in PQ;rewrite steps_rename in PQ.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HD) as PD;rewrite destination_rename in PD.
 eapply ex_elim;[exact (ArithmeticNormalStepProgram.exists_model G (history_carrier f) (g 10) (Succ (history_carrier f)))|].
 unfold shift_formula;rewrite result_rename.
 match goal with |-derives (?A::?C) _=>pose proof (and_right _ _ _ (here C A)) as HK end.
 match type of HK with derives ?C ?A=>pose proof (eq_rect A (fun B=>derives C B) HK _ (history_step_shift f (shift_term (g 10)) (Var 0))) as PK end.
 eapply (ArithmeticElementaryForwardBridge.with_models _ (fun z=>shift_term (f z))
   (fun z=>match z with 14=>Var 0|_=>shift_term (g z) end)).
 - relax PB.
 - relax PQ.
 - exact PK.
 - relax PI.
 - relax PD.
Defined.
Definition with_base G f g (HB:derives G (base f g))
 (HI:derives G (inputs f)) (HD:derives G (destination f)) : derives G (result f).
Proof.
 pose proof (renaming _ _ Datatypes.S HB) as PB;rewrite base_rename in PB.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HD) as PD;rewrite destination_rename in PD.
 eapply ex_elim;[exact (ArithmeticNormalStepProgram.exists_model G (steps f) (g 5) (Succ (steps f)))|].
 unfold shift_formula;rewrite result_rename.
 match goal with |-derives (?A::?C) _=>pose proof (and_right _ _ _ (here C A)) as HQ end.
 match type of HQ with derives ?C ?A=>pose proof (eq_rect A (fun B=>derives C B) HQ _ (forward_step_shift f (shift_term (g 5)) (Var 0))) as PQ end.
 eapply (with_forward_steps _ (fun z=>shift_term (f z))
   (fun z=>match z with 13=>Var 0|_=>shift_term (g z) end)).
 - relax PB.
 - exact PQ.
 - relax PI.
 - relax PD.
Defined.
End ArithmeticElementaryForwardSteps.
Print Assumptions ArithmeticElementaryForwardSteps.with_base.
