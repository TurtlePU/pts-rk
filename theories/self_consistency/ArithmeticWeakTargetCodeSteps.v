(** The two literal WeakTarget clauses satisfy the bounded envelope
    invariant. Original external premises and recursive steps are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticProductComparison ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSetup ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSyntax ArithmeticScopeViews ArithmeticRawExponentBudget.
From PTSrk.SelfConsistency Require Import ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticSubstitutionCodeEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSyntax ArithmeticWeakTargetNodeValues.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeBeta ArithmeticWeakTargetCodeFunction ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticWeakTargetCodeSteps.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticSubstitutionCodeSetup.ArithmeticSubstitutionCodeSetup.
Import ArithmeticSubstitutionCodeSyntax.ArithmeticSubstitutionCodeSyntax.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Import ArithmeticWeakTargetCodeSetup.ArithmeticWeakTargetCodeSetup.
Import ArithmeticWeakTargetCodeSyntax.ArithmeticWeakTargetCodeSyntax.
Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition beta_branch G W R V T N H K S C t n d u s e
 (HM:derives G (models W R V T N H K S C))
 (HI:derives G (inputs W R V T N H K S C t n d u s e)) :
 branch target_beta G V R (Succ W) T (Succ V) (query WeakTarget [n;t;d;u]) (result K S e s u).
Proof.
 pose proof (push 7 V G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM;cbn [rename_term] in PM.
 pose proof (push 7 V G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?L _=>
 pose proof (argument L target_beta R (Succ W) T (Succ V) (slot WeakTarget)
 [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument L target_beta R (Succ W) T (Succ V) (slot WeakTarget)
 [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument L target_beta R (Succ W) T (Succ V) (slot WeakTarget)
 [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;t;d;u] 3 eq_refl (here _ _)) as EO;
 pose proof (external_premise L target_beta R (Succ W) T (Succ V)
 (query WeakTarget [n;t;d;u]) 3 Substitute [Zero;Var 3;Var 2;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as FS end.
 cbn [nth] in EN,EI,EO.
 eapply ArithmeticSubstitutionCodeSyntax.result_equal;[apply eq_reflexivity|exact EO|].
 eapply ArithmeticWeakTargetCodeBeta.beta;[relax PM| |exact FS].
eapply inputs_t;[apply symmetry;exact EI|eapply inputs_n;[apply symmetry;exact EN|eapply inputs_u;[apply symmetry;exact EO|relax PI]]].
Defined.
Definition function_branch G W R V T N H K S C t n d u s e
 (HM:derives G (models W R V T N H K S C))
 (HP:derives G (before (property W R V T N H K S C) t))
 (HI:derives G (inputs W R V T N H K S C t n d u s e)) :
 branch target_function G V R (Succ W) T (Succ V) (query WeakTarget [n;t;d;u]) (result K S e s u).
Proof.
 pose proof (push 5 V G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM;cbn [rename_term] in PM.
 pose proof (push 5 V G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (push 5 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?L _=>
 pose proof (argument L target_function R (Succ W) T (Succ V) (slot WeakTarget)
 [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument L target_function R (Succ W) T (Succ V) (slot WeakTarget)
 [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument L target_function R (Succ W) T (Succ V) (slot WeakTarget)
 [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 3 eq_refl (here _ _)) as EO;
 pose proof (argument L target_function R (Succ W) T (Succ V) (slot WeakTarget)
 [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 2 eq_refl (here _ _)) as ED;
 pose proof (recursive_premise L target_function R (Succ W) T (Succ V)
 (query WeakTarget [n;t;d;u]) 0 (slot WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as FW end.
 cbn [nth] in EN,EI,EO,ED.
 eapply ArithmeticSubstitutionCodeSyntax.result_equal;[apply eq_reflexivity|exact EO|].
 eapply ArithmeticWeakTargetCodeFunction.function;[relax PM|relax PP| | |exact FW].
 - eapply right_equality;[exact EI|exact (ArithmeticBinaryConstructors.first_bound _ TApp (Var 1) (Var 2))].
 - eapply inputs_t;[apply symmetry;exact EI|eapply inputs_n;[apply symmetry;exact EN|eapply inputs_u;[apply symmetry;exact EO|eapply inputs_d;[apply symmetry;exact ED|relax PI]]]].
Defined.
End ArithmeticWeakTargetCodeSteps.
Print Assumptions ArithmeticWeakTargetCodeSteps.beta_branch.
Print Assumptions ArithmeticWeakTargetCodeSteps.function_branch.
