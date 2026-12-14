(** Bounded actual readback after prepending a counted head path. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHeadReadbackEnvelope.
Module ArithmeticHeadReadbackOutput.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope.
Definition certificate B M U n t j v:=BEx (Exp (exponent B j))
 (And (envelope (exponent (shift_term B) (shift_term j)) (Var 0))
 (fact (shift_term U) (Succ (shift_term M)) (slot ReadN) [shift_term n;shift_term t;Var 0;shift_term v])).
Lemma certificate_bounded B M U n t j v : bounded (certificate B M U n t j v).
Proof. apply bounded_ex,bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma certificate_rename B M U n t j v f : rename_formula f (certificate B M U n t j v)=
 certificate (rename_term f B) (rename_term f M) (rename_term f U) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f v).
Proof.
 unfold certificate,BEx;cbn [rename_formula rename_term];rewrite ?exponent_rename,?envelope_rename,?fact_rename,?rename_shift;
 cbn [map rename_term lift_rename];rewrite ?exponent_rename,?rename_shift;reflexivity.
Qed.
Lemma certificate_subst B M U n t j v f : subst_formula f (certificate B M U n t j v)=
 certificate (subst_term f B) (subst_term f M) (subst_term f U) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f v).
Proof.
 unfold certificate,BEx;cbn [subst_formula subst_term];rewrite ?exponent_subst,?ArithmeticNaturalTotality.envelope_subst,?fact_subst,?lift_shift;
 cbn [map subst_term lift_subst];rewrite ?exponent_subst,?lift_shift;reflexivity.
Qed.
Definition introduce G B M U n t j v d (HD:derives G (envelope (exponent B j) d))
 (HF:derives G (fact U (Succ M) (slot ReadN) [n;t;d;v])) : derives G (certificate B M U n t j v).
Proof.
 apply (ex_intro _ _ d).
 cbn [inst subst_formula subst_term replace_zero];rewrite ArithmeticNaturalTotality.envelope_subst,fact_subst;
 cbn [map subst_term replace_zero];rewrite !exponent_subst,!instantiate_shift_term.
 apply and_intro;[eapply transitive;[apply extend_right|exact HD]|apply and_intro;assumption].
Defined.
Definition count_equal G B M U n t i j v (HE:derives G (Eq i j))
 (HC:derives G (certificate B M U n t i v)) : derives G (certificate B M U n t j v).
Proof.
 pose proof (eq_subst G i j (certificate (shift_term B) (shift_term M) (shift_term U) (shift_term n) (shift_term t) (Var 0) (shift_term v))) as D.
 unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
 exact (D HE HC).
Defined.
Definition source_equal G B M U n t s j v (HE:derives G (Eq t s))
 (HC:derives G (certificate B M U n t j v)) : derives G (certificate B M U n s j v).
Proof.
 pose proof (eq_subst G t s (certificate (shift_term B) (shift_term M) (shift_term U) (shift_term n) (Var 0) (shift_term j) (shift_term v))) as D.
 unfold inst in D;rewrite !certificate_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
 exact (D HE HC).
Defined.
End ArithmeticHeadReadbackOutput.
Print Assumptions ArithmeticHeadReadbackOutput.introduce.
Print Assumptions ArithmeticHeadReadbackOutput.count_equal.
