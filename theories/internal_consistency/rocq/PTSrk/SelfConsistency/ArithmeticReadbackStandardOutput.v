(** Joint actual witnesses: the counted standard derivation and the original
    readback certificate's expansion count, bounded by that certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticStandardProgram ArithmeticReadbackCostProgram
 ArithmeticReadbackStandardParameters.
Module ArithmeticReadbackStandardOutput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticReadbackStandardParameters.ArithmeticReadbackStandardParameters.
Definition value P normal n t d u j:=And
 (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) normal d j)
 (ArithmeticStandardProgram.fact (standard_bound P) (standard_table P) n t j u).
Definition result P normal n t d u:=BEx d
 (value (rename_parameters S P) normal (shift_term n) (shift_term t) (shift_term d) (shift_term u) (Var 0)).
Lemma value_bounded P normal n t d u j : bounded (value P normal n t d u j).
Proof. apply bounded_and;[apply ArithmeticReadbackCostProgram.fact_bounded|apply ArithmeticStandardProgram.fact_bounded]. Qed.
Lemma result_bounded P normal n t d u : bounded (result P normal n t d u).
Proof. apply bounded_ex,value_bounded. Qed.
Lemma value_rename P normal n t d u j f : rename_formula f (value P normal n t d u j)=
 value (rename_parameters f P) normal (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u) (rename_term f j).
Proof. unfold value;cbn [rename_formula];rewrite ArithmeticReadbackCostProgram.fact_rename,ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma value_subst P normal n t d u j f : subst_formula f (value P normal n t d u j)=
 value (subst_parameters f P) normal (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u) (subst_term f j).
Proof. unfold value;cbn [subst_formula];rewrite ArithmeticReadbackCostProgram.fact_subst,ArithmeticStandardProgram.fact_subst;reflexivity. Qed.
Lemma result_rename P normal n t d u f : rename_formula f (result P normal n t d u)=
 result (rename_parameters f P) normal (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite value_rename,parameters_shift;
 cbn [rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma parameters_lift P f : subst_parameters (lift_subst f) (rename_parameters S P)=rename_parameters S (subst_parameters f P).
Proof. exact (up_parameters_subst 1 P f). Qed.
Lemma result_subst P normal n t d u f : subst_formula f (result P normal n t d u)=
 result (subst_parameters f P) normal (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite value_subst,parameters_lift;
 cbn [subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G P normal n t d u j (HJ:derives G (Le j d))
 (HC:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) normal d j))
 (HS:derives G (ArithmeticStandardProgram.fact (standard_bound P) (standard_table P) n t j u)) :
 derives G (result P normal n t d u).
Proof.
 apply (ex_intro _ _ j);cbn [inst subst_formula subst_term replace_zero];rewrite value_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact HJ|apply and_intro;assumption].
Defined.
Definition context_equal G P normal n t d u k (HE:derives G (Eq n k))
 (HR:derives G (result P normal n t d u)) : derives G (result P normal k t d u).
Proof.
 pose proof (eq_subst G n k (result (rename_parameters S P) normal (Var 0) (shift_term t) (shift_term d) (shift_term u))) as D.
 unfold inst in D;rewrite !result_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;
 rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
Definition source_equal G P normal n t d u s (HE:derives G (Eq t s))
 (HR:derives G (result P normal n t d u)) : derives G (result P normal n s d u).
Proof.
 pose proof (eq_subst G t s (result (rename_parameters S P) normal (shift_term n) (Var 0) (shift_term d) (shift_term u))) as D.
 unfold inst in D;rewrite !result_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;
 rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
Definition code_equal G P normal n t d u c (HE:derives G (Eq d c))
 (HR:derives G (result P normal n t d u)) : derives G (result P normal n t c u).
Proof.
 pose proof (eq_subst G d c (result (rename_parameters S P) normal (shift_term n) (shift_term t) (Var 0) (shift_term u))) as D.
 unfold inst in D;rewrite !result_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;
 rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
Definition target_equal G P normal n t d u v (HE:derives G (Eq u v))
 (HR:derives G (result P normal n t d u)) : derives G (result P normal n t d v).
Proof.
 pose proof (eq_subst G u v (result (rename_parameters S P) normal (shift_term n) (shift_term t) (shift_term d) (Var 0))) as D.
 unfold inst in D;rewrite !result_subst,!parameters_inst in D;cbn [subst_term replace_zero] in D;
 rewrite !instantiate_shift_term in D;exact (D HE HR).
Defined.
Definition fields_equal G P normal n t d u k s c v
 (EN:derives G (Eq n k)) (ET:derives G (Eq t s)) (ED:derives G (Eq d c)) (EU:derives G (Eq u v))
 (HR:derives G (result P normal n t d u)) : derives G (result P normal k s c v).
Proof. eapply context_equal;[exact EN|eapply source_equal;[exact ET|eapply code_equal;[exact ED|eapply target_equal;[exact EU|exact HR]]]]. Defined.
End ArithmeticReadbackStandardOutput.
Print Assumptions ArithmeticReadbackStandardOutput.introduce.
