(** Every literal auxiliary-program clause preserves the concrete joint
    property. All recursive/external premises retain their own carrier guards. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticFactTransport ArithmeticBinaryConstructors
  ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads
  ArithmeticTypingShiftOperations ArithmeticTypingShiftTransport ArithmeticTypingShiftSyntax ArithmeticTypingShiftInvariant
  ArithmeticAuxiliaryTypingConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticOperationLeaves ArithmeticShiftNodeView
  ArithmeticReadbackScopeSyntax ArithmeticTypingShiftWitnesses ArithmeticTypingShiftWitnessView ArithmeticTypingShiftResults.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticHornProofs ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTypingShiftRuleResults.
Module ArithmeticTypingShiftBranches.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import StructuralCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup ArithmeticTypingShiftModels.ArithmeticTypingShiftModels
  ArithmeticTypingShiftCarrier.ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads.ArithmeticTypingShiftHeads
  ArithmeticTypingShiftOperations.ArithmeticTypingShiftOperations ArithmeticTypingShiftTransport.ArithmeticTypingShiftTransport
  ArithmeticTypingShiftSyntax.ArithmeticTypingShiftSyntax ArithmeticTypingShiftInvariant.ArithmeticTypingShiftInvariant.
Import ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Import ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax
  ArithmeticTypingShiftWitnesses.ArithmeticTypingShiftWitnesses ArithmeticTypingShiftResults.ArithmeticTypingShiftResults.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticTypingShiftSyntax.ArithmeticTypingShiftSyntax ArithmeticTypingShiftInvariant.ArithmeticTypingShiftInvariant.
Definition wf_empty_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (src_bound P)))) :
  branch wf_empty G (src_bound P) (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x (inst x (property P)).
Proof.
  push_conditions 0 (src_bound P) HM PM.
  push_candidate 0 (src_bound P) HR PR.

  unfold branch;change (derives (matrix wf_empty (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x::
    context 0 (src_bound P) G) (raise 0 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply wf_intro.
  eapply (ArithmeticTypingShiftRuleResults.empty_result _ (up_parameters 0 P)).
  - apply under;exact PM.
Defined.
Definition wf_extension_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (src_bound P)))) :
  branch wf_extend G (src_bound P) (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x (inst x (property P)).
Proof.
  push_conditions 5 (src_bound P) HM PM.
  push_candidate 5 (src_bound P) HR PR.
  pose proof (push 5 (src_bound P) G _ HB) as PB.

  unfold branch;change (derives (matrix wf_extend (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x::
    context 5 (src_bound P) G) (raise 5 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply wf_intro.
  eapply (ArithmeticTypingShiftRuleResults.extension_result _ (up_parameters 5 P)).
  - apply under;exact PM.
  - apply under;exact PR.
  - exact (recursive_premise _ wf_extend (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 0
      (slot Typing) [(Var 0);(Var 1);(Var 2);unary TSort (Var 3)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ wf_extend (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 1
      (slot Normal) [(Var 0);(Var 2)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ wf_extend (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 0
      Natural [(Var 3);(Var 4)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - eapply left_equality;[apply symmetry;eapply and_left;apply here|apply reflects;apply under;exact PB].
Defined.
Definition sort_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (src_bound P)))) :
  branch typing_sort G (src_bound P) (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x (inst x (property P)).
Proof.
  push_conditions 4 (src_bound P) HM PM.
  push_candidate 4 (src_bound P) HR PR.

  unfold branch;change (derives (matrix typing_sort (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x::
    context 4 (src_bound P) G) (raise 4 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply typing_intro.
  eapply (ArithmeticTypingShiftRuleResults.sort_result _ (up_parameters 4 P)).
  - apply under;exact PM.
  - apply under;exact PR.
  - exact (recursive_premise _ typing_sort (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 0
      (slot Wf) [(Var 0);(Var 1)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ typing_sort (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 0
      Natural [(Var 2);(Var 3)]
      ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition variable_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (src_bound P)))) :
  branch typing_variable G (src_bound P) (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x (inst x (property P)).
Proof.
  push_conditions 5 (src_bound P) HM PM.
  push_candidate 5 (src_bound P) HR PR.

  unfold branch;change (derives (matrix typing_variable (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x::
    context 5 (src_bound P) G) (raise 5 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply typing_intro.
  eapply (ArithmeticTypingShiftRuleResults.variable_result _ (up_parameters 5 P)).
  - apply under;exact PM.
  - apply under;exact PR.
  - exact (recursive_premise _ typing_variable (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 0
      (slot Wf) [(Var 0);(Var 1)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ typing_variable (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 0
      Natural [(Var 2);(Var 3)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ typing_variable (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 1
      Lookup [(Var 1);(Var 3);(Var 4)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - eapply and_left;exact (tests _ typing_variable (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x (here _ _)).
Defined.
Definition product_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (src_bound P)))) :
  branch typing_product G (src_bound P) (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x (inst x (property P)).
Proof.
  push_conditions 12 (src_bound P) HM PM.
  push_candidate 12 (src_bound P) HR PR.

  unfold branch;change (derives (matrix typing_product (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x::
    context 12 (src_bound P) G) (raise 12 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply typing_intro.
  eapply (ArithmeticTypingShiftRuleResults.product_result _ (up_parameters 12 P)).
  - apply under;exact PM.
  - apply under;exact PR.
  - exact (recursive_premise _ typing_product (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 0
      (slot Typing) [(Var 0);(Var 1);(Var 2);unary TSort (Var 6)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_product (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 1
      (slot ReadN) [(Var 0);(Var 2);(Var 5);(Var 4)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_product (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 2
      (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);(Var 3);unary TSort (Var 8)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ typing_product (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 0
      Natural [(Var 6);(Var 7)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ typing_product (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 1
      Natural [(Var 8);(Var 9)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ typing_product (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 2
      Natural [(Var 10);(Var 11)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ typing_product (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 3
      Maximum [Succ (Var 7);(Var 9);(Var 11)]
      ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition lambda_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (src_bound P)))) :
  branch typing_lambda G (src_bound P) (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x (inst x (property P)).
Proof.
  push_conditions 11 (src_bound P) HM PM.
  push_candidate 11 (src_bound P) HR PR.

  unfold branch;change (derives (matrix typing_lambda (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x::
    context 11 (src_bound P) G) (raise 11 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply typing_intro.
  eapply (ArithmeticTypingShiftRuleResults.lambda_result _ (up_parameters 11 P)).
  - apply under;exact PM.
  - apply under;exact PR.
  - exact (recursive_premise _ typing_lambda (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 0
      (slot Typing) [(Var 0);(Var 1);(Var 2);unary TSort (Var 7)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_lambda (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 1
      (slot ReadN) [(Var 0);(Var 2);(Var 6);(Var 4)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_lambda (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 2
      (slot Typing) [(Var 0);(Var 1);(Var 4);unary TSort (Var 7)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_lambda (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 3
      (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);(Var 5);unary TSort (Var 9)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_lambda (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 4
      (slot Normal) [Succ (Var 0);(Var 5)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_lambda (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 5
      (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);(Var 3);(Var 5)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ typing_lambda (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 0
      Natural [(Var 7);(Var 8)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ typing_lambda (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 1
      Natural [(Var 9);(Var 10)]
      ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition application_branch G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (src_bound P)))) :
  branch typing_application G (src_bound P) (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x (inst x (property P)).
Proof.
  push_conditions 15 (src_bound P) HM PM.
  push_candidate 15 (src_bound P) HR PR.

  unfold branch;change (derives (matrix typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x::
    context 15 (src_bound P) G) (raise 15 (inst x (property P)))).
  unfold raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  apply typing_intro.
  eapply (ArithmeticTypingShiftRuleResults.application_result _ (up_parameters 15 P)).
  - apply under;exact PM.
  - apply under;exact PR.
  - exact (recursive_premise _ typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 0
      (slot Typing) [(Var 0);(Var 1);(Var 2);binary TPi (Var 4) (Var 5)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 1
      (slot Typing) [(Var 0);(Var 1);(Var 3);(Var 4)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 2
      (slot Typing) [(Var 0);(Var 1);(Var 8);(Var 4)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 3
      (slot Typing) [(Var 0);(Var 1);(Var 4);unary TSort (Var 9)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 4
      (slot Typing) [Succ (Var 0);binary GExtend (Var 1) (Var 4);(Var 5);unary TSort (Var 11)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 5
      (slot Typing) [(Var 0);(Var 1);(Var 6);unary TSort (Var 11)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 6
      (slot Normal) [(Var 0);(Var 6)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 7
      (slot ReadN) [(Var 0);(Var 3);(Var 7);(Var 8)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (recursive_premise _ typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 8
      (slot ReadN) [(Var 0);(Var 14);(Var 13);(Var 6)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 0
      Natural [(Var 9);(Var 10)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 1
      Natural [(Var 11);(Var 12)]
      ltac:(cbn;lia) eq_refl (here _ _)).
  - exact (external_premise _ typing_application (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x 2
      Substitute [Zero;(Var 8);(Var 5);(Var 14)]
      ltac:(cbn;lia) eq_refl (here _ _)).
Defined.
Definition other_branch G P Q x r op xs (EH:head (body r)=invoke op xs)
  (HW:opcode_number op<>opcode_number (slot Wf)) (HT:opcode_number op<>opcode_number (slot Typing)) :
  branch r G (src_bound P) (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x (inst x (property P)).
Proof.
  unfold branch,raise;rewrite renamed_instance,property_rename.
  eapply property_equal;[eapply and_left;apply here|].
  rewrite EH;apply other_intro;assumption.
Defined.
Definition all_branches G P Q x (HM:derives G (conditions P)) (HR:derives G (candidate P Q))
  (HB:derives G (Le (Succ x) (Succ (src_bound P)))) :
  branches program G (src_bound P) (src_original P) (Succ (src_bound P)) Q (Succ (src_bound P)) x (inst x (property P)).
Proof.
  unfold program,all_operations,selected;cbn [map concat List.app].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[exact (wf_empty_branch G P Q x HM HR HB)|].
  split;[exact (wf_extension_branch G P Q x HM HR HB)|].
  split;[exact (sort_branch G P Q x HM HR HB)|].
  split;[exact (variable_branch G P Q x HM HR HB)|].
  split;[exact (product_branch G P Q x HM HR HB)|].
  split;[exact (lambda_branch G P Q x HM HR HB)|].
  split;[exact (application_branch G P Q x HM HR HB)|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  split;[eapply other_branch;[reflexivity|discriminate|discriminate]|].
  exact tt.
Defined.
End ArithmeticTypingShiftBranches.
Print Assumptions ArithmeticTypingShiftBranches.all_branches.
