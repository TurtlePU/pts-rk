(** Literal scoped Standard states and the five bounded witnesses retained after one constructed normal step. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHistoryStandardBounds ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticWitnessAssignments.
Module ArithmeticHistoryStandardSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHistoryStandardBounds.ArithmeticHistoryStandardBounds.
Definition state B R N H S n t j u:=And (ArithmeticStandardChainSyntax.common B R N H S) (And (fact R (Succ B) Scope [n;u]) (ArithmeticStandardProgram.fact B S n t j u)).
Lemma state_rename B R N H S n t j u f : rename_formula f (state B R N H S n t j u)=state (rename_term f B) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f S) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold state;cbn [rename_formula];rewrite ArithmeticStandardChainSyntax.common_rename,fact_rename,ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma state_subst B R N H S n t j u f : subst_formula f (state B R N H S n t j u)=state (subst_term f B) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f S) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold state;cbn [subst_formula];rewrite ArithmeticStandardChainSyntax.common_subst,fact_subst,ArithmeticStandardProgram.fact_subst;reflexivity. Qed.
Lemma state_bounded B R N H S n t j u : bounded (state B R N H S n t j u).
Proof. apply bounded_and;[apply ArithmeticStandardChainSyntax.common_bounded|apply bounded_and;[apply fact_bounded|apply ArithmeticStandardProgram.fact_bounded]]. Qed.
Definition models G B R N H S n t j u (HI:derives G (state B R N H S n t j u)) : derives G (ArithmeticStandardChainSyntax.common B R N H S).
Proof. eapply and_left;exact HI. Defined.
Definition scope G B R N H S n t j u (HI:derives G (state B R N H S n t j u)) : derives G (fact R (Succ B) Scope [n;u]).
Proof. eapply and_left;eapply and_right;exact HI. Defined.
Definition path G B R N H S n t j u (HI:derives G (state B R N H S n t j u)) : derives G (ArithmeticStandardProgram.fact B S n t j u).
Proof. eapply and_right;eapply and_right;exact HI. Defined.
Definition point B n t u R N H S j:=state (target B) R N H S n t j u.
Lemma point_rename B n t u R N H S j f : rename_formula f (point B n t u R N H S j)=point (rename_term f B) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f S) (rename_term f j).
Proof. unfold point;rewrite state_rename,target_rename;reflexivity. Qed.
Lemma point_subst B n t u R N H S j f : subst_formula f (point B n t u R N H S j)=point (subst_term f B) (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f S) (subst_term f j).
Proof. unfold point;rewrite state_subst,target_subst;reflexivity. Qed.
Lemma point_bounded B n t u R N H S j : bounded (point B n t u R N H S j).
Proof. apply state_bounded. Qed.
Definition package B n t u:=exists_block 5 (storage B) (point (up 5 B) (up 5 n) (up 5 t) (up 5 u) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma package_rename B n t u f : rename_formula f (package B n t u)=package (rename_term f B) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,!up_rename;cbn [rename_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma package_subst B n t u f : subst_formula f (package B n t u)=package (subst_term f B) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,!lifted_up;cbn [subst_term lift_many lift_rename lifts lift_subst];reflexivity. Qed.
Lemma package_bounded B n t u : bounded (package B n t u).
Proof. apply exists_bounded,point_bounded. Qed.
Definition introduce G B n t u R N H S j
 (BR:derives G (Le R (storage B)))
 (BN:derives G (Le N (storage B)))
 (BH:derives G (Le H (storage B)))
 (BS:derives G (Le S (storage B)))
 (HP:derives G (point B n t u R N H S j)) : derives G (package B n t u).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun k=>match k with 4=>R|3=>N|2=>H|1=>S|_=>j end)).
 - intros [|[|[|[|[|k]]]]] HK;try lia;cbn;try assumption.
   eapply transitive;[apply reflects;exact (field_bound G S (Succ (target B)) Context [n;t;j;u] 2 (path G (target B) R N H S n t j u HP))|apply extend_right].
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HP.
Defined.

End ArithmeticHistoryStandardSyntax.
