(** Genuine source/target models, explicit data capacities, and one bounded prefix step. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHeadPathProgram.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticNormalStepProgram ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadPathDataBounds ArithmeticTermTowerBounds ArithmeticWeakPruningBounds ArithmeticWeakPruningSyntax ArithmeticBoundedWeakRecovery ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStrongInduction ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadRecoverySyntax ArithmeticHeadPathComposition ArithmeticStandardPrependCore ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticNormalizedFacts ArithmeticDomainDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticHeadRecoveryPrefix.
Module ArithmeticHeadRecoveryConditions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticHeadRecoverySyntax.ArithmeticHeadRecoverySyntax
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition conditions (f:nat->term):=
 And (model (f 0) (f 1) (Succ (f 0)))
 (And (ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2)))
 (And (ArithmeticHeadPathProgram.model (f 4) (f 3) (Succ (f 2)) (f 5))
 (And (model (f 6) (f 7) (Succ (f 6)))
 (And (ArithmeticNormalizedFacts.model (f 8) (f 7) (Succ (f 6)) (f 9) (Succ (f 8)))
 (And (ArithmeticHeadPathProgram.model (f 10) (f 9) (Succ (f 8)) (f 11))
 (And (Le (ArithmeticStandardBounds.limit (f 2)) (f 4))
 (And (Le (f 14) (f 2))
 (And (Le (ArithmeticBoundedWeakRecovery.original_bound (data (f 12) (f 13) (f 14))) (f 6))
 (And (Le (ArithmeticBoundedWeakRecovery.normal_bound (data (f 12) (f 13) (f 14))) (f 8))
 (And (Le (head_limit (data (f 12) (f 13) (f 14)) (f 14)) (f 10))
 (And (fact (f 1) (Succ (f 0)) Scope [f 12;f 13])
 (Le (f 15) (data (f 12) (f 13) (f 14)))))))))))))).
Lemma conditions_rename f rho : rename_formula rho (conditions f)=conditions (fun i=>rename_term rho (f i)).
Proof. unfold conditions;cbn [rename_formula rename_term];rewrite !ArithmeticCheckerFacts.model_rename,!ArithmeticNormalizedFacts.model_rename,!ArithmeticHeadPathProgram.model_rename,ArithmeticStandardBounds.limit_rename,ArithmeticBoundedWeakRecovery.original_bound_rename,ArithmeticBoundedWeakRecovery.normal_bound_rename,head_limit_rename,ArithmeticCheckerFacts.fact_rename,!data_rename;reflexivity. Qed.
Definition source_original G f (HI:derives G (conditions f)) : derives G (model (f 0) (f 1) (Succ (f 0))).
Proof. eapply and_left;do 0 eapply and_right;exact HI. Defined.
Definition source_normal G f (HI:derives G (conditions f)) : derives G (ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2))).
Proof. eapply and_left;do 1 eapply and_right;exact HI. Defined.
Definition source_path G f (HI:derives G (conditions f)) : derives G (ArithmeticHeadPathProgram.model (f 4) (f 3) (Succ (f 2)) (f 5)).
Proof. eapply and_left;do 2 eapply and_right;exact HI. Defined.
Definition target_original G f (HI:derives G (conditions f)) : derives G (model (f 6) (f 7) (Succ (f 6))).
Proof. eapply and_left;do 3 eapply and_right;exact HI. Defined.
Definition target_normal G f (HI:derives G (conditions f)) : derives G (ArithmeticNormalizedFacts.model (f 8) (f 7) (Succ (f 6)) (f 9) (Succ (f 8))).
Proof. eapply and_left;do 4 eapply and_right;exact HI. Defined.
Definition target_path G f (HI:derives G (conditions f)) : derives G (ArithmeticHeadPathProgram.model (f 10) (f 9) (Succ (f 8)) (f 11)).
Proof. eapply and_left;do 5 eapply and_right;exact HI. Defined.
Definition source_capacity G f (HI:derives G (conditions f)) : derives G (Le (ArithmeticStandardBounds.limit (f 2)) (f 4)).
Proof. eapply and_left;do 6 eapply and_right;exact HI. Defined.
Definition count_capacity G f (HI:derives G (conditions f)) : derives G (Le (f 14) (f 2)).
Proof. eapply and_left;do 7 eapply and_right;exact HI. Defined.
Definition original_capacity G f (HI:derives G (conditions f)) : derives G (Le (ArithmeticBoundedWeakRecovery.original_bound (data (f 12) (f 13) (f 14))) (f 6)).
Proof. eapply and_left;do 8 eapply and_right;exact HI. Defined.
Definition normal_capacity G f (HI:derives G (conditions f)) : derives G (Le (ArithmeticBoundedWeakRecovery.normal_bound (data (f 12) (f 13) (f 14))) (f 8)).
Proof. eapply and_left;do 9 eapply and_right;exact HI. Defined.
Definition path_capacity G f (HI:derives G (conditions f)) : derives G (Le (head_limit (data (f 12) (f 13) (f 14)) (f 14)) (f 10)).
Proof. eapply and_left;do 10 eapply and_right;exact HI. Defined.
Definition root_scope G f (HI:derives G (conditions f)) : derives G (fact (f 1) (Succ (f 0)) Scope [f 12;f 13]).
Proof. eapply and_left;do 11 eapply and_right;exact HI. Defined.
Definition final_bound G f (HI:derives G (conditions f)) : derives G (Le (f 15) (data (f 12) (f 13) (f 14))).
Proof. do 12 eapply and_right;exact HI. Defined.
Definition prefix_bound G f k t (HI:derives G (conditions f))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) (f 13) k t))
 (HK:derives G (Le k (f 14))) : derives G (Le t (data (f 12) (f 13) (f 14))).
Proof. eapply ArithmeticHeadRecoveryPrefix.endpoint_bound;
 [exact (source_original G f HI)|exact (source_normal G f HI)|exact (source_path G f HI)|exact (root_scope G f HI)|exact HP|exact HK]. Defined.
Definition identity_finish G f t i k (HI:derives G (conditions f))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) (f 13) k t))
 (HK:derives G (Le (Add k i) (f 14)))
 (EI:derives G (Eq Zero i)) (ET:derives G (Eq t (f 15))) :
 derives G (ArithmeticHeadPathProgram.fact (f 10) (f 11) (f 12) t i (f 15)).
Proof.
 assert (BT:derives G (Le t (data (f 12) (f 13) (f 14))))
 by (eapply prefix_bound;[exact HI|exact HP|eapply transitive;[apply extend_right|exact HK]]).
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|exact EI|exact ET|].
 eapply ArithmeticHeadPathProgram.identity;[exact (target_path G f HI)|].
 eapply head_cover;[exact (path_capacity G f HI)|apply n_data|exact BT|apply zero|exact BT].
Defined.
Definition advance G f t i k j w s (HI:derives G (conditions f))
 (PAST:derives G (before (property (f 4) (f 5) (f 10) (f 11) (f 12) (f 13) (f 15) (f 14)) j))
 (HJ:derives G (Le (Succ i) j))
 (HP:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) (f 13) k t))
 (HW:derives G (ArithmeticWeakPruningSyntax.weak (f 2) (f 3) (f 12) t w s))
 (HF:derives G (ArithmeticHeadPathProgram.fact (f 4) (f 5) (f 12) s i (f 15)))
 (HK:derives G (Le (Add k (Succ i)) (f 14))) :
 derives G (ArithmeticHeadPathProgram.fact (f 10) (f 11) (f 12) t (Succ i) (f 15)).
Proof.
 pose proof (ArithmeticHeadRecoveryPrefix.next_count G k i (f 14) HK) as NEXTCOUNT.
 pose proof (ArithmeticHeadRecoveryPrefix.extend_prefix G (f 2) (f 3) (f 4) (f 5) (f 12) (f 13) k t i w s (f 14)
 (source_path G f HI) (source_capacity G f HI) (count_capacity G f HI) HP HW HK) as PREFIX.
 assert (BT:derives G (Le t (data (f 12) (f 13) (f 14))))
 by (eapply prefix_bound;[exact HI|exact HP|eapply transitive;[apply extend_right|exact HK]]).
 assert (BS:derives G (Le s (data (f 12) (f 13) (f 14))))
 by (eapply prefix_bound;[exact HI|exact PREFIX|eapply transitive;[apply extend_right|exact NEXTCOUNT]]).
 pose proof (prior G (f 4) (f 5) (f 10) (f 11) (f 12) (f 13) (f 15) (f 14) i s (Succ k) j PAST HJ HF PREFIX NEXTCOUNT) as TAIL.
 eapply ArithmeticHeadRecoveryPrefix.prepend_result;
 [exact (target_path G f HI)|exact (path_capacity G f HI)|apply n_data|exact BT|exact (final_bound G f HI)|exact BS|
 eapply transitive;[apply extend_left|exact HK]|exact TAIL|].
 eapply ArithmeticBoundedWeakRecovery.fixed;
 [exact (source_original G f HI)|exact (source_normal G f HI)|exact (target_original G f HI)|exact (target_normal G f HI)|
 exact (original_capacity G f HI)|exact (normal_capacity G f HI)|exact HW|].
 apply and_intro;[apply n_data|apply and_intro;[exact BT|exact BS]].
Defined.
End ArithmeticHeadRecoveryConditions.
Print Assumptions ArithmeticHeadRecoveryConditions.advance.
