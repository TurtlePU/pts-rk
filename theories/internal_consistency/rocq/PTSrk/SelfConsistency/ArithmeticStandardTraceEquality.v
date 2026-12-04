(** Equality transport for all four fields of the actual structural output. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticStandardTraceParameters ArithmeticStandardTraceSyntax ArithmeticStandardTraceBudget.
Module ArithmeticStandardTraceEquality.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax.
Definition context_equal G P n t j u v (HE:derives G (Eq n v)) (HR:derives G (output P n t j u)) : derives G (output P v t j u).
Proof.
 pose proof (eq_subst G n v (output (rename_parameters S P) (Var 0) (shift_term t) (shift_term j) (shift_term u))) as D.
 unfold inst in D;rewrite !output_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
Definition source_equal G P n t j u v (HE:derives G (Eq t v)) (HR:derives G (output P n t j u)) : derives G (output P n v j u).
Proof.
 pose proof (eq_subst G t v (output (rename_parameters S P) (shift_term n) (Var 0) (shift_term j) (shift_term u))) as D.
 unfold inst in D;rewrite !output_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
Definition count_equal G P n t j u v (HE:derives G (Eq j v)) (HR:derives G (output P n t j u)) : derives G (output P n t v u).
Proof.
 pose proof (eq_subst G j v (output (rename_parameters S P) (shift_term n) (shift_term t) (Var 0) (shift_term u))) as D.
 unfold inst in D;rewrite !output_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
Definition target_equal G P n t j u v (HE:derives G (Eq u v)) (HR:derives G (output P n t j u)) : derives G (output P n t j v).
Proof.
 pose proof (eq_subst G u v (output (rename_parameters S P) (shift_term n) (shift_term t) (shift_term j) (Var 0))) as D.
 unfold inst in D;rewrite !output_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
Definition budget_equal G j k u v (EJ:derives G (Eq j k)) (EU:derives G (Eq u v)) : derives G (Eq (ArithmeticStandardTraceBudget.budget j u) (ArithmeticStandardTraceBudget.budget k v)).
Proof. apply multiplication;[apply successor;exact EJ|exact EU]. Defined.
Definition fields_equal G P n t j u m a k v (EN:derives G (Eq n m)) (ET:derives G (Eq t a))
 (EJ:derives G (Eq j k)) (EU:derives G (Eq u v)) (HR:derives G (output P n t j u)) : derives G (output P m a k v).
Proof. eapply context_equal;[exact EN|eapply source_equal;[exact ET|eapply count_equal;[exact EJ|eapply target_equal;[exact EU|exact HR]]]]. Defined.
End ArithmeticStandardTraceEquality.
Print Assumptions ArithmeticStandardTraceEquality.fields_equal.
