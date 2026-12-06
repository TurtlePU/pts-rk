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
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSetup ArithmeticWeakTargetNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSyntax ArithmeticWeakTargetNodeValues.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeBeta ArithmeticOriginalStepCodeNodes ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepProgram.
Module ArithmeticOriginalStepCodeSteps.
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
Import ArithmeticOriginalStepCodeSetup.ArithmeticOriginalStepCodeSetup.
Import ArithmeticOriginalStepCodeSyntax.ArithmeticOriginalStepCodeSyntax.
Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition beta_branch G W R V T N H K S C t n u s e
 (HM:derives G (models W R V T N H K S C))
 (HI:derives G (inputs W R V T N H K S C t n u s e)) :
 branch ArithmeticOriginalStepProgram.beta_rule G V R (Succ W) T (Succ V) (ArithmeticOriginalStepProgram.query n t u) (result K S e s u).
Proof.
 pose proof (push 5 V G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 5 V G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 unfold branch;unfold raise;rewrite result_rename.
 match goal with |-derives ?L _=>
 pose proof (argument L ArithmeticOriginalStepProgram.beta_rule R (Succ W) T (Succ V) Context
 [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);Var 4] [n;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument L ArithmeticOriginalStepProgram.beta_rule R (Succ W) T (Succ V) Context
 [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);Var 4] [n;t;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument L ArithmeticOriginalStepProgram.beta_rule R (Succ W) T (Succ V) Context
 [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);Var 4] [n;t;u] 2 eq_refl (here _ _)) as EO;
 pose proof (external_premise L ArithmeticOriginalStepProgram.beta_rule R (Succ W) T (Succ V)
 (ArithmeticOriginalStepProgram.query n t u) 0 Substitute [Zero;Var 3;Var 2;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as FS end.
 cbn [nth] in EN,EI,EO.
 eapply ArithmeticSubstitutionCodeSyntax.result_equal;[apply eq_reflexivity|exact EO|].
 eapply ArithmeticOriginalStepCodeBeta.beta;[relax PM| |exact FS].
 eapply inputs_t;[apply symmetry;exact EI|eapply inputs_n;[apply symmetry;exact EN|eapply inputs_u;[apply symmetry;exact EO|relax PI]]].
Defined.
Definition left_branch G q W R V T N H K S C t n u s e
 (HM:derives G (models W R V T N H K S C))
 (HP:derives G (before (property W R V T N H K S C) t))
 (HI:derives G (inputs W R V T N H K S C t n u s e)) :
 branch (ArithmeticOriginalStepProgram.left_rule q) G V R (Succ W) T (Succ V) (ArithmeticOriginalStepProgram.query n t u) (result K S e s u).
Proof.
 pose proof (push 4 V G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 4 V G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch;rewrite ArithmeticOriginalStepProgram.left_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?L _=>
 pose proof (argument L (ArithmeticOriginalStepProgram.left_rule q) R (Succ W) T (Succ V) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 2)] [n;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument L (ArithmeticOriginalStepProgram.left_rule q) R (Succ W) T (Succ V) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 2)] [n;t;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument L (ArithmeticOriginalStepProgram.left_rule q) R (Succ W) T (Succ V) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 2)] [n;t;u] 2 eq_refl (here _ _)) as EO;
 pose proof (recursive_premise L (ArithmeticOriginalStepProgram.left_rule q) R (Succ W) T (Succ V)
 (ArithmeticOriginalStepProgram.query n t u) 0 Context [Var 0;Var 1;Var 3]
 ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as FS end.
 rewrite ArithmeticOriginalStepProgram.left_size in EN,EI,EO,FS;
 cbn [nth] in EN,EI,EO.
 eapply ArithmeticSubstitutionCodeSyntax.result_equal;[apply eq_reflexivity|exact EO|].
 eapply ArithmeticOriginalStepCodeNodes.left_node;[relax PM|relax PP| | |exact FS].
 - eapply right_equality;[exact EI|exact (ArithmeticBinaryConstructors.first_bound _ (tag q) (Var 1) (Var 2))].
 -  eapply inputs_t;[apply symmetry;exact EI|eapply inputs_n;[apply symmetry;exact EN|eapply inputs_u;[apply symmetry;exact EO|relax PI]]].
Defined.
Definition right_branch G q W R V T N H K S C t n u s e
 (HM:derives G (models W R V T N H K S C))
 (HP:derives G (before (property W R V T N H K S C) t))
 (HI:derives G (inputs W R V T N H K S C t n u s e)) :
 branch (ArithmeticOriginalStepProgram.right_rule q) G V R (Succ W) T (Succ V) (ArithmeticOriginalStepProgram.query n t u) (result K S e s u).
Proof.
 pose proof (push 4 V G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 4 V G _ HI) as PI;unfold raise in PI;rewrite inputs_rename in PI.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch;rewrite ArithmeticOriginalStepProgram.right_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?L _=>
 pose proof (argument L (ArithmeticOriginalStepProgram.right_rule q) R (Succ W) T (Succ V) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 1) (Var 3)] [n;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument L (ArithmeticOriginalStepProgram.right_rule q) R (Succ W) T (Succ V) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 1) (Var 3)] [n;t;u] 1 eq_refl (here _ _)) as EI;
 pose proof (argument L (ArithmeticOriginalStepProgram.right_rule q) R (Succ W) T (Succ V) Context
 [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 1) (Var 3)] [n;t;u] 2 eq_refl (here _ _)) as EO;
 pose proof (recursive_premise L (ArithmeticOriginalStepProgram.right_rule q) R (Succ W) T (Succ V)
 (ArithmeticOriginalStepProgram.query n t u) 0 Context [next q (Var 0);Var 2;Var 3]
 ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as FS end.
 rewrite ArithmeticOriginalStepProgram.right_size in EN,EI,EO,FS;
 cbn [nth] in EN,EI,EO.
 eapply ArithmeticSubstitutionCodeSyntax.result_equal;[apply eq_reflexivity|exact EO|].
 eapply ArithmeticOriginalStepCodeNodes.right_node;[relax PM|relax PP| | |exact FS].
 - eapply right_equality;[exact EI|exact (ArithmeticBinaryConstructors.second_bound _ (tag q) (Var 1) (Var 2))].
 -  eapply inputs_t;[apply symmetry;exact EI|eapply inputs_n;[apply symmetry;exact EN|eapply inputs_u;[apply symmetry;exact EO|relax PI]]].
Defined.
End ArithmeticOriginalStepCodeSteps.
