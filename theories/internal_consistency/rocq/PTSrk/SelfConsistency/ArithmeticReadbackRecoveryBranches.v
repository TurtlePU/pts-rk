(** All seven literal full-readback clauses satisfy the fixed-model
    recovery invariant, including both annotations and the hidden expansion
    input. Every branch consumes the original accepted clause instance. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetNodesSyntax
 ArithmeticTermNodesProgram ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticReadbackStepReserve
 ArithmeticRecoveredReadbackStep ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackFunctionSyntax ArithmeticTermNodesRecovery ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetModelRecovery ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySetup ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticTermNodesBounds ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySyntax ArithmeticRawExponentBudget
 ArithmeticAdditionOrder ArithmeticReadbackCountReserve ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryResources ArithmeticReadbackConstructors
 ArithmeticReadbackNodeCases ArithmeticScopeViews ArithmeticTermNodesViews ArithmeticWeakTargetNodeValues.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryConstructors ArithmeticReadbackRecoveryExpansion.
Module ArithmeticReadbackRecoveryBranches.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticReadbackRecoverySetup.ArithmeticReadbackRecoverySetup
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticReadbackRecoverySyntax.ArithmeticReadbackRecoverySyntax.
Import ArithmeticReadbackRecoveryResources.ArithmeticReadbackRecoveryResources
 ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition read_atomic_branch G P c n t v s a e
 (HM:derives G (conditions P)) (HP:derives G (before (property P) c))
 (HI:derives G (data P true c n t v s a e)) :
 branch read_atomic G (source_normal_bound P) (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (query ReadN [n;t;c;v]) (result P true n t c v).
Proof.
 pose proof (push 4 (source_normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (source_normal_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 (source_normal_bound P) G _ HI) as PI;unfold raise in PI;rewrite data_rename in PI.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?G _=>pose proof (argument G read_atomic (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadN)
 [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;c;v] 0 eq_refl (here _ _)) as EN;
 change (derives G (Eq (Var 0) (up 4 n))) in EN end.
 match goal with |-derives ?G _=>pose proof (argument G read_atomic (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadN)
 [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;c;v] 1 eq_refl (here _ _)) as ET;
 change (derives G (Eq (Var 1) (up 4 t))) in ET end.
 match goal with |-derives ?G _=>pose proof (argument G read_atomic (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadN)
 [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;c;v] 2 eq_refl (here _ _)) as EC;
 change (derives G (Eq (unary CVar (Var 2)) (up 4 c))) in EC end.
 match goal with |-derives ?G _=>pose proof (argument G read_atomic (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadN)
 [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;c;v] 3 eq_refl (here _ _)) as EV;
 change (derives G (Eq (Var 3) (up 4 v))) in EV end.
 match goal with |-derives ?G _=>assert (IL:derives G (data (up_parameters 4 P) true
 (unary CVar (Var 2)) (Var 0) (Var 1) (Var 3) (up 4 s) (up 4 a) (up 4 e))) by
 (eapply data_c;[apply symmetry;exact EC|eapply data_n;[apply symmetry;exact EN|eapply data_t;[apply symmetry;exact ET|eapply data_v;[apply symmetry;exact EV|relax PI]]]]) end.
 match goal with |-derives ?G _=>pose proof (recursive_premise G read_atomic (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P))
 (query ReadN [n;t;c;v]) 0 (slot ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as F0 end.
 eapply (ArithmeticFactTransport.transport _ (target_normal (up_parameters 4 P)) (Succ (target_normal_bound (up_parameters 4 P))) (slot ReadN) [Var 0;Var 1;unary CVar (Var 2);Var 3]);
 [repeat split;assumption|].
 eapply (ArithmeticReadbackRecoveryConstructors.atomic _ (up_parameters 4 P) (up 4 c) (Var 0) (Var 1) (Var 3) (up 4 s) (up 4 a) (up 4 e) (Var 2));
 [relax PM|relax PP|exact EC|exact IL|exact F0].
Defined.
Definition read_lambda_branch G P c n t v s a e
 (HM:derives G (conditions P)) (HP:derives G (before (property P) c))
 (HI:derives G (data P true c n t v s a e)) :
 branch read_lambda G (source_normal_bound P) (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (query ReadN [n;t;c;v]) (result P true n t c v).
Proof.
 pose proof (push 7 (source_normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (source_normal_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 (source_normal_bound P) G _ HI) as PI;unfold raise in PI;rewrite data_rename in PI.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?G _=>pose proof (argument G read_lambda (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadN)
 [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] [n;t;c;v] 0 eq_refl (here _ _)) as EN;
 change (derives G (Eq (Var 0) (up 7 n))) in EN end.
 match goal with |-derives ?G _=>pose proof (argument G read_lambda (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadN)
 [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] [n;t;c;v] 1 eq_refl (here _ _)) as ET;
 change (derives G (Eq (binary TLam (Var 1) (Var 2)) (up 7 t))) in ET end.
 match goal with |-derives ?G _=>pose proof (argument G read_lambda (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadN)
 [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] [n;t;c;v] 2 eq_refl (here _ _)) as EC;
 change (derives G (Eq (binary CAbstraction (Var 3) (Var 4)) (up 7 c))) in EC end.
 match goal with |-derives ?G _=>pose proof (argument G read_lambda (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadN)
 [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] [n;t;c;v] 3 eq_refl (here _ _)) as EV;
 change (derives G (Eq (binary TLam (Var 5) (Var 6)) (up 7 v))) in EV end.
 match goal with |-derives ?G _=>assert (IL:derives G (data (up_parameters 7 P) true
 (binary CAbstraction (Var 3) (Var 4)) (Var 0) (binary TLam (Var 1) (Var 2)) (binary TLam (Var 5) (Var 6)) (up 7 s) (up 7 a) (up 7 e))) by
 (eapply data_c;[apply symmetry;exact EC|eapply data_n;[apply symmetry;exact EN|eapply data_t;[apply symmetry;exact ET|eapply data_v;[apply symmetry;exact EV|relax PI]]]]) end.
 match goal with |-derives ?G _=>pose proof (recursive_premise G read_lambda (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P))
 (query ReadN [n;t;c;v]) 0 (slot ReadN) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as F0 end.
 match goal with |-derives ?G _=>pose proof (recursive_premise G read_lambda (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P))
 (query ReadN [n;t;c;v]) 1 (slot ReadN) [Succ (Var 0);Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as F1 end.
 eapply (ArithmeticFactTransport.transport _ (target_normal (up_parameters 7 P)) (Succ (target_normal_bound (up_parameters 7 P))) (slot ReadN) [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)]);
 [repeat split;assumption|].
 eapply (ArithmeticReadbackRecoveryConstructors.node _ LamNode (up_parameters 7 P) (up 7 c) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (up 7 s) (up 7 a) (up 7 e));
 [relax PM|relax PP|exact EC|exact IL|exact F0|exact F1].
Defined.
Definition read_expand_branch G P c n t v s a e
 (HM:derives G (conditions P)) (HP:derives G (before (property P) c))
 (HI:derives G (data P true c n t v s a e)) :
 branch read_expand G (source_normal_bound P) (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (query ReadN [n;t;c;v]) (result P true n t c v).
Proof.
 pose proof (push 6 (source_normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 6 (source_normal_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 6 (source_normal_bound P) G _ HI) as PI;unfold raise in PI;rewrite data_rename in PI.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?G _=>pose proof (argument G read_expand (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadN)
 [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;c;v] 0 eq_refl (here _ _)) as EN;
 change (derives G (Eq (Var 0) (up 6 n))) in EN end.
 match goal with |-derives ?G _=>pose proof (argument G read_expand (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadN)
 [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;c;v] 1 eq_refl (here _ _)) as ET;
 change (derives G (Eq (Var 1) (up 6 t))) in ET end.
 match goal with |-derives ?G _=>pose proof (argument G read_expand (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadN)
 [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;c;v] 2 eq_refl (here _ _)) as EC;
 change (derives G (Eq (binary CConversion (Var 2) (Var 3)) (up 6 c))) in EC end.
 match goal with |-derives ?G _=>pose proof (argument G read_expand (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadN)
 [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;c;v] 3 eq_refl (here _ _)) as EV;
 change (derives G (Eq (Var 4) (up 6 v))) in EV end.
 match goal with |-derives ?G _=>assert (IL:derives G (data (up_parameters 6 P) true
 (binary CConversion (Var 2) (Var 3)) (Var 0) (Var 1) (Var 4) (up 6 s) (up 6 a) (up 6 e))) by
 (eapply data_c;[apply symmetry;exact EC|eapply data_n;[apply symmetry;exact EN|eapply data_t;[apply symmetry;exact ET|eapply data_v;[apply symmetry;exact EV|relax PI]]]]) end.
 match goal with |-derives ?G _=>pose proof (recursive_premise G read_expand (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P))
 (query ReadN [n;t;c;v]) 0 (slot WeakTarget) [Var 0;Var 1;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as F0 end.
 match goal with |-derives ?G _=>pose proof (recursive_premise G read_expand (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P))
 (query ReadN [n;t;c;v]) 1 (slot ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as F1 end.
 eapply (ArithmeticFactTransport.transport _ (target_normal (up_parameters 6 P)) (Succ (target_normal_bound (up_parameters 6 P))) (slot ReadN) [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4]);
 [repeat split;assumption|].
 eapply (ArithmeticReadbackRecoveryExpansion.expand _ (up_parameters 6 P) (up 6 c) (Var 0) (Var 1) (Var 4) (up 6 s) (up 6 a) (up 6 e) (Var 2) (Var 3) (Var 5));
 [relax PM|relax PP|exact EC|exact IL|exact F0|exact F1].
Defined.
Definition read_sort_branch G P c n t v s a e
 (HM:derives G (conditions P)) (HP:derives G (before (property P) c))
 (HI:derives G (data P false c n t v s a e)) :
 branch read_sort G (source_normal_bound P) (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (query ReadA [n;t;c;v]) (result P false n t c v).
Proof.
 pose proof (push 2 (source_normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (source_normal_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 (source_normal_bound P) G _ HI) as PI;unfold raise in PI;rewrite data_rename in PI.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?G _=>pose proof (argument G read_sort (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;unary TSort (Var 1);atom TSort;unary TSort (Var 1)] [n;t;c;v] 0 eq_refl (here _ _)) as EN;
 change (derives G (Eq (Var 0) (up 2 n))) in EN end.
 match goal with |-derives ?G _=>pose proof (argument G read_sort (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;unary TSort (Var 1);atom TSort;unary TSort (Var 1)] [n;t;c;v] 1 eq_refl (here _ _)) as ET;
 change (derives G (Eq (unary TSort (Var 1)) (up 2 t))) in ET end.
 match goal with |-derives ?G _=>pose proof (argument G read_sort (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;unary TSort (Var 1);atom TSort;unary TSort (Var 1)] [n;t;c;v] 2 eq_refl (here _ _)) as EC;
 change (derives G (Eq (atom TSort) (up 2 c))) in EC end.
 match goal with |-derives ?G _=>pose proof (argument G read_sort (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;unary TSort (Var 1);atom TSort;unary TSort (Var 1)] [n;t;c;v] 3 eq_refl (here _ _)) as EV;
 change (derives G (Eq (unary TSort (Var 1)) (up 2 v))) in EV end.
 match goal with |-derives ?G _=>assert (IL:derives G (data (up_parameters 2 P) false
 (atom TSort) (Var 0) (unary TSort (Var 1)) (unary TSort (Var 1)) (up 2 s) (up 2 a) (up 2 e))) by
 (eapply data_c;[apply symmetry;exact EC|eapply data_n;[apply symmetry;exact EN|eapply data_t;[apply symmetry;exact ET|eapply data_v;[apply symmetry;exact EV|relax PI]]]]) end.
 eapply (ArithmeticFactTransport.transport _ (target_normal (up_parameters 2 P)) (Succ (target_normal_bound (up_parameters 2 P))) (slot ReadA) [Var 0;unary TSort (Var 1);atom TSort;unary TSort (Var 1)]);
 [repeat split;assumption|].
 eapply (ArithmeticReadbackRecoveryConstructors.leaf _ false (up_parameters 2 P) (Var 0) (Var 1) (up 2 s) (up 2 a) (up 2 e));[relax PM|exact IL].
Defined.
Definition read_variable_branch G P c n t v s a e
 (HM:derives G (conditions P)) (HP:derives G (before (property P) c))
 (HI:derives G (data P false c n t v s a e)) :
 branch read_variable G (source_normal_bound P) (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (query ReadA [n;t;c;v]) (result P false n t c v).
Proof.
 pose proof (push 2 (source_normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (source_normal_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 (source_normal_bound P) G _ HI) as PI;unfold raise in PI;rewrite data_rename in PI.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?G _=>pose proof (argument G read_variable (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;unary TVar (Var 1);atom TVar;unary TVar (Var 1)] [n;t;c;v] 0 eq_refl (here _ _)) as EN;
 change (derives G (Eq (Var 0) (up 2 n))) in EN end.
 match goal with |-derives ?G _=>pose proof (argument G read_variable (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;unary TVar (Var 1);atom TVar;unary TVar (Var 1)] [n;t;c;v] 1 eq_refl (here _ _)) as ET;
 change (derives G (Eq (unary TVar (Var 1)) (up 2 t))) in ET end.
 match goal with |-derives ?G _=>pose proof (argument G read_variable (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;unary TVar (Var 1);atom TVar;unary TVar (Var 1)] [n;t;c;v] 2 eq_refl (here _ _)) as EC;
 change (derives G (Eq (atom TVar) (up 2 c))) in EC end.
 match goal with |-derives ?G _=>pose proof (argument G read_variable (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;unary TVar (Var 1);atom TVar;unary TVar (Var 1)] [n;t;c;v] 3 eq_refl (here _ _)) as EV;
 change (derives G (Eq (unary TVar (Var 1)) (up 2 v))) in EV end.
 match goal with |-derives ?G _=>assert (IL:derives G (data (up_parameters 2 P) false
 (atom TVar) (Var 0) (unary TVar (Var 1)) (unary TVar (Var 1)) (up 2 s) (up 2 a) (up 2 e))) by
 (eapply data_c;[apply symmetry;exact EC|eapply data_n;[apply symmetry;exact EN|eapply data_t;[apply symmetry;exact ET|eapply data_v;[apply symmetry;exact EV|relax PI]]]]) end.
 eapply (ArithmeticFactTransport.transport _ (target_normal (up_parameters 2 P)) (Succ (target_normal_bound (up_parameters 2 P))) (slot ReadA) [Var 0;unary TVar (Var 1);atom TVar;unary TVar (Var 1)]);
 [repeat split;assumption|].
 eapply (ArithmeticReadbackRecoveryConstructors.leaf _ true (up_parameters 2 P) (Var 0) (Var 1) (up 2 s) (up 2 a) (up 2 e));[relax PM|exact IL].
Defined.
Definition read_product_branch G P c n t v s a e
 (HM:derives G (conditions P)) (HP:derives G (before (property P) c))
 (HI:derives G (data P false c n t v s a e)) :
 branch read_product G (source_normal_bound P) (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (query ReadA [n;t;c;v]) (result P false n t c v).
Proof.
 pose proof (push 7 (source_normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (source_normal_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 (source_normal_bound P) G _ HI) as PI;unfold raise in PI;rewrite data_rename in PI.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?G _=>pose proof (argument G read_product (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [n;t;c;v] 0 eq_refl (here _ _)) as EN;
 change (derives G (Eq (Var 0) (up 7 n))) in EN end.
 match goal with |-derives ?G _=>pose proof (argument G read_product (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [n;t;c;v] 1 eq_refl (here _ _)) as ET;
 change (derives G (Eq (binary TPi (Var 1) (Var 2)) (up 7 t))) in ET end.
 match goal with |-derives ?G _=>pose proof (argument G read_product (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [n;t;c;v] 2 eq_refl (here _ _)) as EC;
 change (derives G (Eq (binary TPi (Var 3) (Var 4)) (up 7 c))) in EC end.
 match goal with |-derives ?G _=>pose proof (argument G read_product (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [n;t;c;v] 3 eq_refl (here _ _)) as EV;
 change (derives G (Eq (binary TPi (Var 5) (Var 6)) (up 7 v))) in EV end.
 match goal with |-derives ?G _=>assert (IL:derives G (data (up_parameters 7 P) false
 (binary TPi (Var 3) (Var 4)) (Var 0) (binary TPi (Var 1) (Var 2)) (binary TPi (Var 5) (Var 6)) (up 7 s) (up 7 a) (up 7 e))) by
 (eapply data_c;[apply symmetry;exact EC|eapply data_n;[apply symmetry;exact EN|eapply data_t;[apply symmetry;exact ET|eapply data_v;[apply symmetry;exact EV|relax PI]]]]) end.
 match goal with |-derives ?G _=>pose proof (recursive_premise G read_product (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P))
 (query ReadA [n;t;c;v]) 0 (slot ReadN) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as F0 end.
 match goal with |-derives ?G _=>pose proof (recursive_premise G read_product (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P))
 (query ReadA [n;t;c;v]) 1 (slot ReadN) [Succ (Var 0);Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as F1 end.
 eapply (ArithmeticFactTransport.transport _ (target_normal (up_parameters 7 P)) (Succ (target_normal_bound (up_parameters 7 P))) (slot ReadA) [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)]);
 [repeat split;assumption|].
 eapply (ArithmeticReadbackRecoveryConstructors.node _ PiNode (up_parameters 7 P) (up 7 c) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (up 7 s) (up 7 a) (up 7 e));
 [relax PM|relax PP|exact EC|exact IL|exact F0|exact F1].
Defined.
Definition read_application_branch G P c n t v s a e
 (HM:derives G (conditions P)) (HP:derives G (before (property P) c))
 (HI:derives G (data P false c n t v s a e)) :
 branch read_application G (source_normal_bound P) (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (query ReadA [n;t;c;v]) (result P false n t c v).
Proof.
 pose proof (push 7 (source_normal_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (source_normal_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 7 (source_normal_bound P) G _ HI) as PI;unfold raise in PI;rewrite data_rename in PI.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?G _=>pose proof (argument G read_application (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)] [n;t;c;v] 0 eq_refl (here _ _)) as EN;
 change (derives G (Eq (Var 0) (up 7 n))) in EN end.
 match goal with |-derives ?G _=>pose proof (argument G read_application (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)] [n;t;c;v] 1 eq_refl (here _ _)) as ET;
 change (derives G (Eq (binary TApp (Var 1) (Var 2)) (up 7 t))) in ET end.
 match goal with |-derives ?G _=>pose proof (argument G read_application (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)] [n;t;c;v] 2 eq_refl (here _ _)) as EC;
 change (derives G (Eq (binary TApp (Var 3) (Var 4)) (up 7 c))) in EC end.
 match goal with |-derives ?G _=>pose proof (argument G read_application (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P)) (slot ReadA)
 [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)] [n;t;c;v] 3 eq_refl (here _ _)) as EV;
 change (derives G (Eq (binary TApp (Var 5) (Var 6)) (up 7 v))) in EV end.
 match goal with |-derives ?G _=>assert (IL:derives G (data (up_parameters 7 P) false
 (binary TApp (Var 3) (Var 4)) (Var 0) (binary TApp (Var 1) (Var 2)) (binary TApp (Var 5) (Var 6)) (up 7 s) (up 7 a) (up 7 e))) by
 (eapply data_c;[apply symmetry;exact EC|eapply data_n;[apply symmetry;exact EN|eapply data_t;[apply symmetry;exact ET|eapply data_v;[apply symmetry;exact EV|relax PI]]]]) end.
 match goal with |-derives ?G _=>pose proof (recursive_premise G read_application (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P))
 (query ReadA [n;t;c;v]) 0 (slot ReadA) [Var 0;Var 1;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as F0 end.
 match goal with |-derives ?G _=>pose proof (recursive_premise G read_application (source_table P) (Succ (source_bound P)) (source_normal P) (Succ (source_normal_bound P))
 (query ReadA [n;t;c;v]) 1 (slot ReadN) [Var 0;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as F1 end.
 eapply (ArithmeticFactTransport.transport _ (target_normal (up_parameters 7 P)) (Succ (target_normal_bound (up_parameters 7 P))) (slot ReadA) [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)]);
 [repeat split;assumption|].
 eapply (ArithmeticReadbackRecoveryConstructors.node _ AppNode (up_parameters 7 P) (up 7 c) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (up 7 s) (up 7 a) (up 7 e));
 [relax PM|relax PP|exact EC|exact IL|exact F0|exact F1].
Defined.
End ArithmeticReadbackRecoveryBranches.
Print Assumptions ArithmeticReadbackRecoveryBranches.read_expand_branch.
Print Assumptions ArithmeticReadbackRecoveryBranches.read_lambda_branch.
