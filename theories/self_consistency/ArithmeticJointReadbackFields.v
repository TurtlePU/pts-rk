(** Equality transport for the original joint replacement inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticJointReadbackSetup ArithmeticJointReadbackData.
Module ArithmeticJointReadbackFields.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup ArithmeticJointReadbackData.ArithmeticJointReadbackData.
Definition replacement_t_equal G P normal r n k E F t c N x v w l s a e y
 (EQ:derives G (Eq t y)) (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (replacement P normal r n k E F y c N x v w l s a e).
Proof.
 pose proof (eq_subst G t y (replacement (rename_parameters Datatypes.S P) normal (shift_term r) (shift_term n) (shift_term k) (shift_term E) (shift_term F) (Var 0) (shift_term c) (shift_term N) (shift_term x) (shift_term v) (shift_term w) (shift_term l) (shift_term s) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !replacement_subst,!parameters_inst,!instantiate_shift_term in H;
 cbn [subst_term replace_zero] in H;exact (H EQ HI).
Defined.
Definition replacement_c_equal G P normal r n k E F t c N x v w l s a e y
 (EQ:derives G (Eq c y)) (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (replacement P normal r n k E F t y N x v w l s a e).
Proof.
 pose proof (eq_subst G c y (replacement (rename_parameters Datatypes.S P) normal (shift_term r) (shift_term n) (shift_term k) (shift_term E) (shift_term F) (shift_term t) (Var 0) (shift_term N) (shift_term x) (shift_term v) (shift_term w) (shift_term l) (shift_term s) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !replacement_subst,!parameters_inst,!instantiate_shift_term in H;
 cbn [subst_term replace_zero] in H;exact (H EQ HI).
Defined.
Definition replacement_N_equal G P normal r n k E F t c N x v w l s a e y
 (EQ:derives G (Eq N y)) (HI:derives G (replacement P normal r n k E F t c N x v w l s a e)) : derives G (replacement P normal r n k E F t c y x v w l s a e).
Proof.
 pose proof (eq_subst G N y (replacement (rename_parameters Datatypes.S P) normal (shift_term r) (shift_term n) (shift_term k) (shift_term E) (shift_term F) (shift_term t) (shift_term c) (Var 0) (shift_term x) (shift_term v) (shift_term w) (shift_term l) (shift_term s) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !replacement_subst,!parameters_inst,!instantiate_shift_term in H;
 cbn [subst_term replace_zero] in H;exact (H EQ HI).
Defined.
Definition application_f_equal G P r n f c F u d U v w l s q a e y
 (EQ:derives G (Eq f y)) (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (application P r n y c F u d U v w l s q a e).
Proof.
 pose proof (eq_subst G f y (application (rename_parameters Datatypes.S P) (shift_term r) (shift_term n) (Var 0) (shift_term c) (shift_term F) (shift_term u) (shift_term d) (shift_term U) (shift_term v) (shift_term w) (shift_term l) (shift_term s) (shift_term q) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !application_subst,!parameters_inst,!instantiate_shift_term in H;
 cbn [subst_term replace_zero] in H;exact (H EQ HI).
Defined.
Definition application_c_equal G P r n f c F u d U v w l s q a e y
 (EQ:derives G (Eq c y)) (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (application P r n f y F u d U v w l s q a e).
Proof.
 pose proof (eq_subst G c y (application (rename_parameters Datatypes.S P) (shift_term r) (shift_term n) (shift_term f) (Var 0) (shift_term F) (shift_term u) (shift_term d) (shift_term U) (shift_term v) (shift_term w) (shift_term l) (shift_term s) (shift_term q) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !application_subst,!parameters_inst,!instantiate_shift_term in H;
 cbn [subst_term replace_zero] in H;exact (H EQ HI).
Defined.
Definition application_F_equal G P r n f c F u d U v w l s q a e y
 (EQ:derives G (Eq F y)) (HI:derives G (application P r n f c F u d U v w l s q a e)) : derives G (application P r n f c y u d U v w l s q a e).
Proof.
 pose proof (eq_subst G F y (application (rename_parameters Datatypes.S P) (shift_term r) (shift_term n) (shift_term f) (shift_term c) (Var 0) (shift_term u) (shift_term d) (shift_term U) (shift_term v) (shift_term w) (shift_term l) (shift_term s) (shift_term q) (shift_term a) (shift_term e))) as H.
 unfold inst in H;rewrite !application_subst,!parameters_inst,!instantiate_shift_term in H;
 cbn [subst_term replace_zero] in H;exact (H EQ HI).
Defined.
End ArithmeticJointReadbackFields.
Print Assumptions ArithmeticJointReadbackFields.replacement_N_equal.
Print Assumptions ArithmeticJointReadbackFields.application_F_equal.
