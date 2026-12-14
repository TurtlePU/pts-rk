(** Equality transport for the original joint replacement inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticJointReadbackSetup ArithmeticJointReadbackData.
Module ArithmeticJointReadbackEquality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup ArithmeticJointReadbackData.ArithmeticJointReadbackData.
Definition replacement_x_equal G P normal r n k E F t c N x v w l s a e y
 (EQ:derives G (Eq x y))
 (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) :
 derives G (replacement P normal r n k E F t c N y v w l s a e).
Proof.
 pose proof (eq_subst G x y (replacement (rename_parameters Datatypes.S P) normal (shift_term r) (shift_term n) (shift_term k) (shift_term E) (shift_term F) (shift_term t) (shift_term c) (shift_term N) (Var 0) (shift_term v) (shift_term w) (shift_term l) (shift_term s) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !replacement_subst,!parameters_inst,!instantiate_shift_term in H;
 cbn [subst_term replace_zero] in H;exact (H EQ HI).
Defined.
Definition replacement_v_equal G P normal r n k E F t c N x v w l s a e y
 (EQ:derives G (Eq v y))
 (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) :
 derives G (replacement P normal r n k E F t c N x y w l s a e).
Proof.
 pose proof (eq_subst G v y (replacement (rename_parameters Datatypes.S P) normal (shift_term r) (shift_term n) (shift_term k) (shift_term E) (shift_term F) (shift_term t) (shift_term c) (shift_term N) (shift_term x) (Var 0) (shift_term w) (shift_term l) (shift_term s) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !replacement_subst,!parameters_inst,!instantiate_shift_term in H;
 cbn [subst_term replace_zero] in H;exact (H EQ HI).
Defined.
End ArithmeticJointReadbackEquality.
Print Assumptions ArithmeticJointReadbackEquality.replacement_x_equal.
Print Assumptions ArithmeticJointReadbackEquality.replacement_v_equal.
