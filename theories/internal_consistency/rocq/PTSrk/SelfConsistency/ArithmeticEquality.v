(** Equality deductions in the independent EA calculus. These are proof data,
    not invocations of the standard-model interpretation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic.
Import ListNotations.
Module ArithmeticEquality.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic.

Lemma rename_term_ext t:forall f g,(forall i,f i=g i)->rename_term f t=rename_term g t.
Proof. induction t;intros;cbn [rename_term];f_equal;auto. Qed.
Lemma rename_term_comp t:forall f g,
 rename_term f(rename_term g t)=rename_term(fun i=>f(g i))t.
Proof. induction t;intros;cbn [rename_term];f_equal;auto. Qed.
Lemma subst_rename_term t:forall f g,
 subst_term f(rename_term g t)=subst_term(fun i=>f(g i))t.
Proof. induction t;intros;cbn [rename_term subst_term];f_equal;auto. Qed.
Lemma subst_term_ext t:forall f g,(forall i,f i=g i)->subst_term f t=subst_term g t.
Proof. induction t;intros;cbn [subst_term];f_equal;auto. Qed.
Lemma subst_term_identity t:subst_term Var t=t.
Proof. induction t;cbn [subst_term];congruence. Qed.
Lemma instantiate_shift_term s t:subst_term(replace_zero s)(shift_term t)=t.
Proof. unfold shift_term;rewrite subst_rename_term;apply subst_term_identity. Qed.
Lemma shift_renamed t rho:
 shift_term(rename_term rho t)=rename_term(fun i=>S(rho i))t.
Proof. apply rename_term_comp. Qed.

Definition symmetry G s t(d:derives G(Eq s t)):derives G(Eq t s).
Proof.
 pose proof(eq_subst G s t(Eq(Var 0)(shift_term s)))as E.
 cbn [inst subst_formula subst_term replace_zero] in E.
 rewrite !instantiate_shift_term in E;exact(E d(eq_reflexivity G s)).
Defined.
Definition transitivity G s t u(d:derives G(Eq s t))(e:derives G(Eq t u)):
 derives G(Eq s u).
Proof.
 pose proof(eq_subst G t u(Eq(shift_term s)(Var 0)))as E.
 cbn [inst subst_formula subst_term replace_zero] in E.
 rewrite !instantiate_shift_term in E;exact(E e d).
Defined.
Definition successor G s t(d:derives G(Eq s t)):derives G(Eq(Succ s)(Succ t)).
Proof.
 pose proof(eq_subst G s t(Eq(shift_term(Succ s))(Succ(Var 0))))as E.
 cbn [inst subst_formula subst_term replace_zero] in E.
 rewrite !instantiate_shift_term in E;exact(E d(eq_reflexivity G(Succ s))).
Defined.
Definition exponential G s t(d:derives G(Eq s t)):derives G(Eq(Exp s)(Exp t)).
Proof.
 pose proof(eq_subst G s t(Eq(shift_term(Exp s))(Exp(Var 0))))as E.
 cbn [inst subst_formula subst_term replace_zero] in E.
 rewrite !instantiate_shift_term in E;exact(E d(eq_reflexivity G(Exp s))).
Defined.
Definition addition_left G s t u(d:derives G(Eq s t)):
 derives G(Eq(Add s u)(Add t u)).
Proof.
 pose proof(eq_subst G s t(Eq(shift_term(Add s u))(Add(Var 0)(shift_term u))))as E.
 cbn [inst subst_formula subst_term replace_zero] in E.
 rewrite !instantiate_shift_term in E;exact(E d(eq_reflexivity G(Add s u))).
Defined.
Definition addition_right G s t u(d:derives G(Eq s t)):
 derives G(Eq(Add u s)(Add u t)).
Proof.
 pose proof(eq_subst G s t(Eq(shift_term(Add u s))(Add(shift_term u)(Var 0))))as E.
 cbn [inst subst_formula subst_term replace_zero] in E.
 rewrite !instantiate_shift_term in E;exact(E d(eq_reflexivity G(Add u s))).
Defined.
Definition addition G s t u v(d:derives G(Eq s t))(e:derives G(Eq u v)):
 derives G(Eq(Add s u)(Add t v)):=
 transitivity G _ _ _ (addition_left G s t u d)(addition_right G u v t e).
Definition multiplication_left G s t u(d:derives G(Eq s t)):
 derives G(Eq(Mul s u)(Mul t u)).
Proof.
 pose proof(eq_subst G s t(Eq(shift_term(Mul s u))(Mul(Var 0)(shift_term u))))as E.
 cbn [inst subst_formula subst_term replace_zero] in E.
 rewrite !instantiate_shift_term in E;exact(E d(eq_reflexivity G(Mul s u))).
Defined.
Definition multiplication_right G s t u(d:derives G(Eq s t)):
 derives G(Eq(Mul u s)(Mul u t)).
Proof.
 pose proof(eq_subst G s t(Eq(shift_term(Mul u s))(Mul(shift_term u)(Var 0))))as E.
 cbn [inst subst_formula subst_term replace_zero] in E.
 rewrite !instantiate_shift_term in E;exact(E d(eq_reflexivity G(Mul u s))).
Defined.
Definition multiplication G s t u v(d:derives G(Eq s t))(e:derives G(Eq u v)):
 derives G(Eq(Mul s u)(Mul t v)):=
 transitivity G _ _ _ (multiplication_left G s t u d)(multiplication_right G u v t e).
End ArithmeticEquality.
Print Assumptions ArithmeticEquality.symmetry.
Print Assumptions ArithmeticEquality.multiplication.
