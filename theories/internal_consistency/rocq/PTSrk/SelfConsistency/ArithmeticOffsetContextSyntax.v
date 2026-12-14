(** Least finite direct-offset contexts. The amount is fixed externally;
    lifting never presupposes the target well-formedness being proved. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticPositiveSyntax ArithmeticPositiveActions
 ArithmeticBoundedHornOperator ArithmeticHornOperatorActions ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax
 ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticContextInsertionBounds ArithmeticOffsetContextParameters ArithmeticOffsetContextData.
Module ArithmeticOffsetContextSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions
 ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticHornOperatorActions.ArithmeticHornOperatorActions
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticContextInsertionBounds.ArithmeticContextInsertionBounds ArithmeticOffsetContextParameters.ArithmeticOffsetContextParameters
 ArithmeticOffsetContextData.ArithmeticOffsetContextData.
Lemma context_bound_rename P f : context_bound (rename_parameters f P)=rename_term f (context_bound P).
Proof. reflexivity. Qed.
Definition base_operator P:=witnesses 3 (context_bound P)
 (Guard (base_point (up_parameters 3 P) (Var 3) (Var 0) (Var 1) (Var 2))).
Definition lift_operator P:=witnesses 6 (context_bound P)
 (Both (Guard (Eq (query (Succ (Var 0)) (binary GExtend (Var 1) (Var 4))
 (Succ (Var 2)) (binary GExtend (Var 3) (Var 5))) (Var 6)))
 (Both (Reference (query (Var 0) (Var 1) (Var 2) (Var 3)))
 (Guard (guards (up_parameters 6 P) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5))))).
Definition operator P:=Either (base_operator P) (lift_operator P).
Definition model P I r:=least (operator (rename_parameters S P)) I r.
Definition base_at P q:=exists_block 3 (context_bound P)
 (base_point (up_parameters 3 P) (up 3 q) (Var 0) (Var 1) (Var 2)).
Definition lift_at P I r q:=exists_block 6 (context_bound P)
 (lift_point (up_parameters 6 P) (up 6 I) (up 6 r) (up 6 q)
 (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)).
Lemma operator_bounded P : bounded_expression (operator P).
Proof. apply bounded_either.
 - apply witnesses_bounded,bounded_guard,base_point_bounded.
 - apply witnesses_bounded,bounded_both;[apply bounded_guard;constructor|].
   apply bounded_both;[apply bounded_reference|apply bounded_guard,guards_bounded].
Qed.
Lemma base_operator_rename P f : rename (lift_rename f) (base_operator (rename_parameters S P))=
 base_operator (rename_parameters S (rename_parameters f P)).
Proof.
 unfold base_operator;rewrite witnesses_rename;cbn [rename];rewrite base_point_rename,up_parameters_rename,parameters_shift,!context_bound_rename,rename_shift.
 cbn [rename_term lift_many lift_rename];reflexivity.
Qed.
Lemma lift_operator_rename P f : rename (lift_rename f) (lift_operator (rename_parameters S P))=
 lift_operator (rename_parameters S (rename_parameters f P)).
Proof.
 unfold lift_operator;rewrite witnesses_rename;cbn [rename rename_formula];rewrite !query_rename,guards_rename,up_parameters_rename,parameters_shift,!context_bound_rename,rename_shift.
 cbn [rename_term lift_many lift_rename];rewrite !binary_rename;reflexivity.
Qed.
Lemma operator_rename P f : rename (lift_rename f) (operator (rename_parameters S P))=
 operator (rename_parameters S (rename_parameters f P)).
Proof. unfold operator;cbn [rename];rewrite base_operator_rename,lift_operator_rename;reflexivity. Qed.
Lemma model_rename P I r f : rename_formula f (model P I r)=
 model (rename_parameters f P) (rename_term f I) (rename_term f r).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma base_exact P I r q : inst q (formula_of (base_operator (rename_parameters S P)) (shift_term I) (shift_term r))=base_at P q.
Proof.
 unfold base_operator,inst;rewrite context_bound_rename,witnesses_formula,ArithmeticGroundHornSyntax.block_subst,instantiate_shift_term.
 cbn [formula_of];rewrite base_point_subst,up_parameters_subst,parameters_inst.
 cbn [subst_term lifts lift_subst replace_zero];unfold base_at,shift_term,up;rewrite !rename_term_comp;reflexivity.
Qed.
Lemma lift_exact P I r q : inst q (formula_of (lift_operator (rename_parameters S P)) (shift_term I) (shift_term r))=lift_at P I r q.
Proof.
 unfold lift_operator,inst;rewrite context_bound_rename,witnesses_formula,ArithmeticGroundHornSyntax.block_subst,instantiate_shift_term.
 change (exists_block 6 (context_bound P) (subst_formula (lifts 6 (replace_zero q))
 (lift_point (up_parameters 6 (rename_parameters S P)) (up 6 (shift_term I)) (up 6 (shift_term r))
 (Var 6) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5)))=lift_at P I r q).
 rewrite lift_point_subst,up_parameters_subst,parameters_inst,!lifted_up,!instantiate_shift_term.
 cbn [subst_term lifts lift_subst replace_zero];unfold lift_at,shift_term,up;rewrite !rename_term_comp;reflexivity.
Qed.
Definition exists_model G P r : derives G (BEx (capacity r)
 (model (rename_parameters S P) (Var 0) (shift_term r))).
Proof.
 pose proof (construct_least G (operator (rename_parameters S P)) r (operator_bounded _)) as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
End ArithmeticOffsetContextSyntax.
Print Assumptions ArithmeticOffsetContextSyntax.operator_bounded.
Print Assumptions ArithmeticOffsetContextSyntax.exists_model.
