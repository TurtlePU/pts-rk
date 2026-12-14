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
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSetup ArithmeticWeakTargetNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSyntax ArithmeticWeakTargetNodeValues.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning.
Module ArithmeticOriginalStepCodeNodes.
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
Import ArithmeticOriginalStepCodeSetup.ArithmeticOriginalStepCodeSetup.
Import ArithmeticOriginalStepCodeSyntax.ArithmeticOriginalStepCodeSyntax.
Definition left_values G q W R V T N H K S C t n a b u s e i j
 (HM:derives G (models W R V T N H K S C))
 (HP:derives G (before (property W R V T N H K S C) t))
 (DX:derives G (Le (Succ a) t))
 (HI:derives G (inputs W R V T N H K S C (binary (tag q) a b) n (binary (tag q) u b) s e))
 (FS:derives G (step V T n a u))
 (IP:derives G (ArithmeticTermNodesViews.point N H s a b i j)) : derives G (result K S e s (binary (tag q) u b)).
Proof.
 pose proof (and_left _ _ _ IP) as ES.
 pose proof (inputs_s G W R V T N H K S C _ n _ s e _ ES HI) as HJ.
 pose proof (ArithmeticScopeViews.node_children G q W R n a b
 (syntax_model G W R N H K S C (raw_models G W R V T N H K S C HM))
 (data_source_scope G W R V T N H K S C _ n _ s e HI)) as SC.
 assert (EU:derives G (envelope (ArithmeticReplacementCodeBudget.budget (cost K S) e i) u)).
 { eapply prior;[exact HP|exact DX|].
 apply and_intro;[eapply and_left;eapply and_right;exact IP|].
 apply and_intro;[exact (and_left _ _ _ SC)|].
 apply and_intro;[exact FS|].
 apply and_intro;[eapply transitive;[apply ArithmeticRawExponentBudget.child_first|exact (data_context G W R V T N H K S C _ n _ _ e HJ)]|].
 apply and_intro;[eapply transitive;[exact (ArithmeticWeakTargetNodeValues.left_count G N H s a b i j IP)|exact (data_ceiling G W R V T N H K S C _ n _ s e HI)]|].
 apply and_intro.
 - eapply ArithmeticReplacementCodeBudget.first_reserve;exact (data_reserve G W R V T N H K S C _ n _ _ e HJ).
 - eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor;exact (ArithmeticBinaryConstructors.first_bound G (tag q) a b)|exact (data_source G W R V T N H K S C _ n _ s e HI)]. }
 assert (EO:derives G (envelope (ArithmeticReplacementCodeBudget.budget (cost K S) e j) b)).
 { eapply enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|].
 eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor;exact (ArithmeticBinaryConstructors.second_bound G (tag q) a b)|exact (data_source G W R V T N H K S C _ n _ s e HI)]. }
 eapply ArithmeticSubstitutionCodeSyntax.result_equal;[apply symmetry;exact ES|apply eq_reflexivity|].
 eapply (ArithmeticReplacementCodeBudget.node G q (cost K S) e e i j u b);
 [apply cost_floor|apply ArithmeticReplacementCodeBudget.input_lower|exact EU|exact EO].
Defined.
Definition left_node G q W R V T N H K S C t n a b u s e
 (HM:derives G (models W R V T N H K S C))
 (HP:derives G (before (property W R V T N H K S C) t))
 (DX:derives G (Le (Succ a) t))
 (HI:derives G (inputs W R V T N H K S C (binary (tag q) a b) n (binary (tag q) u b) s e))
 (FS:derives G (step V T n a u)) : derives G (result K S e s (binary (tag q) u b)).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G q N H a b s
 (node_model G W R N H K S C (raw_models G W R V T N H K S C HM))
 (data_source_count G W R V T N H K S C _ n _ s e HI)) as HV.
 pose proof (push 2 N G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 2 N G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 N G _ DX) as PD;unfold raise in PD;cbn [rename_formula rename_term] in PD.
 pose proof (push 2 N G _ HI) as PI;unfold raise in PI;rewrite inputs_rename,!binary_rename in PI.
 pose proof (push 2 N G _ FS) as PF;unfold raise in PF;rewrite step_rename  in PF.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename,binary_rename.
 eapply left_values;[relax PM|relax PP|relax PD|relax PI|relax PF|apply here].
Defined.
Definition right_values G q W R V T N H K S C t n a b u s e i j
 (HM:derives G (models W R V T N H K S C))
 (HP:derives G (before (property W R V T N H K S C) t))
 (DX:derives G (Le (Succ b) t))
 (HI:derives G (inputs W R V T N H K S C (binary (tag q) a b) n (binary (tag q) a u) s e))
 (FS:derives G (step V T (next q n) b u))
 (IP:derives G (ArithmeticTermNodesViews.point N H s a b i j)) : derives G (result K S e s (binary (tag q) a u)).
Proof.
 pose proof (and_left _ _ _ IP) as ES.
 pose proof (inputs_s G W R V T N H K S C _ n _ s e _ ES HI) as HJ.
 pose proof (ArithmeticScopeViews.node_children G q W R n a b
 (syntax_model G W R N H K S C (raw_models G W R V T N H K S C HM))
 (data_source_scope G W R V T N H K S C _ n _ s e HI)) as SC.
 assert (EU:derives G (envelope (ArithmeticReplacementCodeBudget.budget (cost K S) e j) u)).
 { eapply prior;[exact HP|exact DX|].
 apply and_intro;[eapply and_right;eapply and_right;exact IP|].
 apply and_intro;[exact (and_right _ _ _ SC)|].
 apply and_intro;[exact FS|].
 apply and_intro;[eapply transitive;[apply ArithmeticRawExponentBudget.child_second|exact (data_context G W R V T N H K S C _ n _ _ e HJ)]|].
 apply and_intro;[eapply transitive;[exact (ArithmeticWeakTargetNodeValues.right_count G N H s a b i j IP)|exact (data_ceiling G W R V T N H K S C _ n _ s e HI)]|].
 apply and_intro.
 - eapply ArithmeticReplacementCodeBudget.second_reserve;[apply ArithmeticReplacementCodeBudget.input_lower|] ;exact (data_reserve G W R V T N H K S C _ n _ _ e HJ).
 - eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor;exact (ArithmeticBinaryConstructors.second_bound G (tag q) a b)|exact (data_source G W R V T N H K S C _ n _ s e HI)]. }
 assert (EO:derives G (envelope (ArithmeticReplacementCodeBudget.budget (cost K S) e i) a)).
 { eapply enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|].
 eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor;exact (ArithmeticBinaryConstructors.first_bound G (tag q) a b)|exact (data_source G W R V T N H K S C _ n _ s e HI)]. }
 eapply ArithmeticSubstitutionCodeSyntax.result_equal;[apply symmetry;exact ES|apply eq_reflexivity|].
 eapply (ArithmeticReplacementCodeBudget.node G q (cost K S) e e i j a u);
 [apply cost_floor|apply ArithmeticReplacementCodeBudget.input_lower|exact EO|exact EU].
Defined.
Definition right_node G q W R V T N H K S C t n a b u s e
 (HM:derives G (models W R V T N H K S C))
 (HP:derives G (before (property W R V T N H K S C) t))
 (DX:derives G (Le (Succ b) t))
 (HI:derives G (inputs W R V T N H K S C (binary (tag q) a b) n (binary (tag q) a u) s e))
 (FS:derives G (step V T (next q n) b u)) : derives G (result K S e s (binary (tag q) a u)).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G q N H a b s
 (node_model G W R N H K S C (raw_models G W R V T N H K S C HM))
 (data_source_count G W R V T N H K S C _ n _ s e HI)) as HV.
 pose proof (push 2 N G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 2 N G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 N G _ DX) as PD;unfold raise in PD;cbn [rename_formula rename_term] in PD.
 pose proof (push 2 N G _ HI) as PI;unfold raise in PI;rewrite inputs_rename,!binary_rename in PI.
 pose proof (push 2 N G _ FS) as PF;unfold raise in PF;rewrite step_rename ,next_rename in PF.
 unfold ArithmeticTermNodesViews.view in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite result_rename,binary_rename.
 eapply right_values;[relax PM|relax PP|relax PD|relax PI|relax PF|apply here].
Defined.
End ArithmeticOriginalStepCodeNodes.
Print Assumptions ArithmeticOriginalStepCodeNodes.left_node.
Print Assumptions ArithmeticOriginalStepCodeNodes.right_node.
