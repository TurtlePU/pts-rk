(** Function-position weak steps use the same fixed affine reserve.
    The unchanged argument is bounded directly by the source envelope. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning.
Module ArithmeticWeakTargetCodeFunction.
Import ArithmeticArgumentPruning.ArithmeticArgumentPruning.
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
Definition function_values G W R V T N H K S C t n f a d g s e i j
 (HM:derives G (models W R V T N H K S C))
 (HP:derives G (before (property W R V T N H K S C) t))
 (DX:derives G (Le (Succ f) t))
 (HI:derives G (inputs W R V T N H K S C (binary TApp f a) n (unary SAppLeft d) (binary TApp g a) s e))
 (FW:derives G (weak V T n f d g))
 (IP:derives G (ArithmeticTermNodesViews.point N H s f a i j)) : derives G (result K S e s (binary TApp g a)).
Proof.
 pose proof (and_left _ _ _ IP) as ES.
 pose proof (inputs_s G W R V T N H K S C _ n _ _ s e _ ES HI) as HJ.
 pose proof (ArithmeticScopeViews.node_children G AppNode W R n f a
  (syntax_model G W R N H K S C (raw_models G W R V T N H K S C HM))
  (data_source_scope G W R V T N H K S C _ n _ _ s e HI)) as SC.
 eapply ArithmeticSubstitutionCodeSyntax.result_equal;[apply symmetry;exact ES|apply eq_reflexivity|].
 eapply (ArithmeticReplacementCodeBudget.node G AppNode (cost K S) e e i j g a);
 [apply cost_floor|apply ArithmeticReplacementCodeBudget.input_lower| |].
 - eapply prior;[exact HP|exact DX|].
   apply and_intro;[eapply and_left;eapply and_right;exact IP|].
   apply and_intro;[exact (and_left _ _ _ SC)|].
   apply and_intro;[exact FW|].
   apply and_intro;[eapply transitive;[apply ArithmeticRawExponentBudget.child_first|exact (data_context G W R V T N H K S C _ n _ _ _ e HJ)]|].
   apply and_intro;[eapply transitive;[exact (ArithmeticWeakTargetNodeValues.left_count G N H s f a i j IP)|exact (data_ceiling G W R V T N H K S C _ n _ _ s e HI)]|].
   apply and_intro;[eapply ArithmeticReplacementCodeBudget.first_reserve;exact (data_reserve G W R V T N H K S C _ n _ _ _ e HJ)|].
   eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor;exact (ArithmeticBinaryConstructors.first_bound G TApp f a)|exact (data_source G W R V T N H K S C _ n _ _ s e HI)].
 - eapply enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|].
   eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor;exact (ArithmeticBinaryConstructors.second_bound G TApp f a)|exact (data_source G W R V T N H K S C _ n _ _ s e HI)].
Defined.
Definition function G W R V T N H K S C t n f a d g s e
 (HM:derives G (models W R V T N H K S C))
 (HP:derives G (before (property W R V T N H K S C) t))
 (DX:derives G (Le (Succ f) t))
 (HI:derives G (inputs W R V T N H K S C (binary TApp f a) n (unary SAppLeft d) (binary TApp g a) s e))
 (FW:derives G (weak V T n f d g)) : derives G (result K S e s (binary TApp g a)).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G AppNode N H f a s
  (node_model G W R N H K S C (raw_models G W R V T N H K S C HM))
  (data_source_count G W R V T N H K S C _ n _ _ s e HI)) as HV.
 pose proof (push 2 N G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM;cbn [rename_term] in PM.
 pose proof (push 2 N G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 N G _ DX) as PD;unfold raise in PD;cbn [rename_formula rename_term] in PD.
 pose proof (push 2 N G _ HI) as PI;unfold raise in PI;rewrite inputs_rename,!binary_rename,unary_rename in PI.
 pose proof (push 2 N G _ FW) as PF;unfold raise in PF;rewrite weak_rename in PF.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename,binary_rename.
 eapply function_values;[relax PM|relax PP|relax PD|relax PI|relax PF|apply here].
Defined.
End ArithmeticWeakTargetCodeFunction.
Print Assumptions ArithmeticWeakTargetCodeFunction.function.
