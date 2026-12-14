(** A bounded root and full-lift representation. Depth is at most one plus
    the original source ambient length; no destination worker is assumed.
    The append certificate itself bounds the represented environment. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticWitnessAssignments ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentZero.
Module ArithmeticWorkerEnvironmentState.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax.
Definition witness_bound P:=Add (base_bound P) (source_bound P).
Definition root_point P n F d h l E:=And (Le d (Succ n)) (And (source_scoped P h l E) (represented P d E F)).
Definition state P n F:=exists_block 4 (witness_bound P)
 (root_point (up_parameters 4 P) (up 4 n) (up 4 F) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma root_point_bounded P n F d h l E : bounded (root_point P n F d h l E).
Proof. apply bounded_and;[constructor|apply bounded_and;[apply fact_bounded|apply represented_bounded]]. Qed.
Lemma state_bounded P n F : bounded (state P n F).
Proof. apply exists_bounded,root_point_bounded. Qed.
Lemma witness_bound_rename P f : rename_term f (witness_bound P)=witness_bound (rename_parameters f P).
Proof. reflexivity. Qed.
Lemma witness_bound_subst P f : subst_term f (witness_bound P)=witness_bound (subst_parameters f P).
Proof. reflexivity. Qed.
Lemma root_point_rename P n F d h l E f : rename_formula f (root_point P n F d h l E)=root_point (rename_parameters f P) (rename_term f n) (rename_term f F) (rename_term f d) (rename_term f h) (rename_term f l) (rename_term f E).
Proof. unfold root_point;cbn [rename_formula rename_term];rewrite source_scoped_rename,represented_rename;reflexivity. Qed.
Lemma root_point_subst P n F d h l E f : subst_formula f (root_point P n F d h l E)=root_point (subst_parameters f P) (subst_term f n) (subst_term f F) (subst_term f d) (subst_term f h) (subst_term f l) (subst_term f E).
Proof. unfold root_point;cbn [subst_formula subst_term];rewrite source_scoped_subst,represented_subst;reflexivity. Qed.
Lemma state_rename P n F f : rename_formula f (state P n F)=state (rename_parameters f P) (rename_term f n) (rename_term f F).
Proof. unfold state;rewrite block_rename,root_point_rename,witness_bound_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma state_subst P n F f : subst_formula f (state P n F)=state (subst_parameters f P) (subst_term f n) (subst_term f F).
Proof. unfold state;rewrite ArithmeticGroundHornSyntax.block_subst,root_point_subst,witness_bound_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition source_field G P h l E j (HS:derives G (source_scoped P h l E)) : derives G (Le (nth j [h;l;E] Zero) (source_bound P)).
Proof. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [h;l;E] j HS). Defined.
Definition introduce G P n F d h l E
 (BD:derives G (Le d (base_bound P))) (HD:derives G (Le d (Succ n)))
 (HS:derives G (source_scoped P h l E)) (HR:derives G (represented P d E F)) : derives G (state P n F).
Proof.
 unfold state;eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun z=>match z with 0=>E|1=>l|2=>h|_=>d end)).
 - intros [|[|[|[|i]]]] Hi;try lia;unfold witness_bound;
   [eapply transitive;[exact (source_field G P h l E 2 HS)|apply extend_left]|
    eapply transitive;[exact (source_field G P h l E 1 HS)|apply extend_left]|
    eapply transitive;[exact (source_field G P h l E 0 HS)|apply extend_left]|
    eapply transitive;[exact BD|apply extend_right]].
 - rewrite root_point_subst,parameters_assign,!assign_up;cbn [subst_term];apply and_intro;[exact HD|apply and_intro;assumption].
Defined.
Definition seed G P n h l E (HM:derives G (conditions P)) (HS:derives G (source_scoped P h l E)) : derives G (state P n E).
Proof. eapply introduce;[apply zero|apply zero|exact HS|exact (ArithmeticIteratedEnvironmentZero.zero_fact G P h l E HM HS)]. Defined.
Definition representation_bound G P d E F (HR:derives G (represented P d E F)) : derives G (Le F (append_bound P)).
Proof.
 unfold represented in HR;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR].
 unfold raise;cbn [rename_formula].
 apply reflects.
 match goal with |-derives ?C _=>exact (field_bound C (up 2 (append_table P)) (Succ (up 2 (append_bound P))) Lookup [Var 1;Var 0;up 2 F] 2 (and_right _ _ _ (and_right _ _ _ (here _ _)))) end.
Defined.
Definition state_bound G P n F (HS:derives G (state P n F)) : derives G (Le F (append_bound P)).
Proof.
 unfold state in HS;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HS].
 unfold raise;cbn [rename_formula].
 eapply (representation_bound _ (up_parameters 4 P) (Var 3) (Var 0) (up 4 F));eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticWorkerEnvironmentState.
Print Assumptions ArithmeticWorkerEnvironmentState.seed.
Print Assumptions ArithmeticWorkerEnvironmentState.state_bound.
