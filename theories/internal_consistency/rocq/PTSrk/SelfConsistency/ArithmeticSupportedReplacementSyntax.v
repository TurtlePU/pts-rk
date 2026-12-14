(** Keep actual replacement, actual output Shift and constructive typing
    support together, bounded by the worker's data allowance. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula
 ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax
 ArithmeticTypingOffsetParameters ArithmeticPrefixTypingSupport ArithmeticTypingSupportSelection.
Module ArithmeticSupportedReplacementSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticBoundedWorkerSetup.ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax.ArithmeticBoundedWorkerSyntax.
Section Mode.
Variable retained:bool.
Definition point_for P Q L m D d r n E t F u v w:=And
 (fact (destination_table P) (Succ (destination_bound P)) (slot Replace) [r;n;E;t;w])
 (And (shifted P Zero v w) ((ArithmeticTypingSupportSelection.support retained) Q L m D d n F u w)).
Definition result_for P Q L m D d r n E t F u v:=BEx (range_bound P)
 (point_for (rename_parameters Datatypes.S P) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q)
 (shift_term L) (shift_term m) (shift_term D) (shift_term d) (shift_term r) (shift_term n)
 (shift_term E) (shift_term t) (shift_term F) (shift_term u) (shift_term v) (Var 0)).
Lemma point_bounded_for P Q L m D d r n E t F u v w : bounded (point_for P Q L m D d r n E t F u v w).
Proof. apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|apply (ArithmeticTypingSupportSelection.support_bounded retained)]]. Qed.
Lemma result_bounded_for P Q L m D d r n E t F u v : bounded (result_for P Q L m D d r n E t F u v).
Proof. apply bounded_ex,point_bounded_for. Qed.
Lemma point_rename_for P Q L m D d r n E t F u v w f : rename_formula f (point_for P Q L m D d r n E t F u v w)=
 point_for (rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_term f L) (rename_term f m) (rename_term f D) (rename_term f d) (rename_term f r)
 (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f F) (rename_term f u) (rename_term f v) (rename_term f w).
Proof. unfold point_for;cbn [rename_formula];rewrite fact_rename,shifted_rename,(ArithmeticTypingSupportSelection.support_rename retained);reflexivity. Qed.
Lemma point_subst_for P Q L m D d r n E t F u v w f : subst_formula f (point_for P Q L m D d r n E t F u v w)=
 point_for (subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q)
 (subst_term f L) (subst_term f m) (subst_term f D) (subst_term f d) (subst_term f r)
 (subst_term f n) (subst_term f E) (subst_term f t) (subst_term f F) (subst_term f u) (subst_term f v) (subst_term f w).
Proof. unfold point_for;cbn [subst_formula];rewrite fact_subst,shifted_subst,(ArithmeticTypingSupportSelection.support_subst retained);reflexivity. Qed.
Lemma result_rename_for P Q L m D d r n E t F u v f : rename_formula f (result_for P Q L m D d r n E t F u v)=
 result_for (rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_term f L) (rename_term f m) (rename_term f D) (rename_term f d) (rename_term f r)
 (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f F) (rename_term f u) (rename_term f v).
Proof. unfold result_for,BEx;cbn [rename_formula rename_term];rewrite point_rename_for,parameters_shift,
 ArithmeticTypingOffsetParameters.parameters_shift,!rename_shift;reflexivity. Qed.
Definition introduce_for G P Q L m D d r n E t F u v w (BW:derives G (Le w (range_bound P)))
 (HR:derives G (fact (destination_table P) (Succ (destination_bound P)) (slot Replace) [r;n;E;t;w]))
 (HS:derives G (shifted P Zero v w))
 (HT:derives G ((ArithmeticTypingSupportSelection.support retained) Q L m D d n F u w)) :
 derives G (result_for P Q L m D d r n E t F u v).
Proof.
 apply (ex_intro _ _ w);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst_for,parameters_inst,
 ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[exact BW|apply and_intro;[exact HR|apply and_intro;assumption]].
Defined.
End Mode.
Definition point P Q L m D d r n E t F u v w:=And
 (fact (destination_table P) (Succ (destination_bound P)) (slot Replace) [r;n;E;t;w])
 (And (shifted P Zero v w) (ArithmeticPrefixTypingSupport.support Q L m D d n F u w)).
Definition result P Q L m D d r n E t F u v:=BEx (range_bound P)
 (point (rename_parameters Datatypes.S P) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q)
 (shift_term L) (shift_term m) (shift_term D) (shift_term d) (shift_term r) (shift_term n)
 (shift_term E) (shift_term t) (shift_term F) (shift_term u) (shift_term v) (Var 0)).
Definition point_bounded := point_bounded_for false.
Definition result_bounded := result_bounded_for false.
Definition point_rename := point_rename_for false.
Definition point_subst := point_subst_for false.
Definition result_rename := result_rename_for false.
Definition introduce := introduce_for false.
End ArithmeticSupportedReplacementSyntax.
Print Assumptions ArithmeticSupportedReplacementSyntax.introduce.
