(** Positive bounded relation operators. References are explicitly confined
    to the finite carrier; guards contain no distinguished relation symbol. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticDigitSubstitution
  ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits.
Module ArithmeticPositiveSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Inductive expression : Type :=
| Guard (A:formula)
| Reference (t:term)
| Both (p q:expression)
| Either (p q:expression)
| Every (b:term) (p:expression)
| SomeValue (b:term) (p:expression).
Fixpoint formula_of p T n := match p with
| Guard A=>A
| Reference t=>And (Le (Succ t) n) (member T t)
| Both p q=>And (formula_of p T n) (formula_of q T n)
| Either p q=>Or (formula_of p T n) (formula_of q T n)
| Every b p=>BAll b (formula_of p (shift_term T) (shift_term n))
| SomeValue b p=>BEx b (formula_of p (shift_term T) (shift_term n)) end.
Fixpoint rename f p := match p with
| Guard A=>Guard (rename_formula f A)
| Reference t=>Reference (rename_term f t)
| Both p q=>Both (rename f p) (rename f q)
| Either p q=>Either (rename f p) (rename f q)
| Every b p=>Every (rename_term f b) (rename (lift_rename f) p)
| SomeValue b p=>SomeValue (rename_term f b) (rename (lift_rename f) p) end.
Fixpoint substitute s p := match p with
| Guard A=>Guard (subst_formula s A)
| Reference t=>Reference (subst_term s t)
| Both p q=>Both (substitute s p) (substitute s q)
| Either p q=>Either (substitute s p) (substitute s q)
| Every b p=>Every (subst_term s b) (substitute (lift_subst s) p)
| SomeValue b p=>SomeValue (subst_term s b) (substitute (lift_subst s) p) end.
Inductive bounded_expression : expression->Prop :=
| bounded_guard A : bounded A->bounded_expression (Guard A)
| bounded_reference t : bounded_expression (Reference t)
| bounded_both p q : bounded_expression p->bounded_expression q->bounded_expression (Both p q)
| bounded_either p q : bounded_expression p->bounded_expression q->bounded_expression (Either p q)
| bounded_every b p : bounded_expression p->bounded_expression (Every b p)
| bounded_some b p : bounded_expression p->bounded_expression (SomeValue b p).
Lemma formula_rename p : forall T n f,rename_formula f (formula_of p T n)=
  formula_of (rename f p) (rename_term f T) (rename_term f n).
Proof.
  induction p;intros;cbn [formula_of rename rename_formula];rewrite ?member_rename,?IHp1,?IHp2;
    try reflexivity;cbn [BAll BEx rename_formula rename_term];rewrite IHp,!rename_shift;reflexivity.
Qed.
Lemma formula_subst p : forall T n s,subst_formula s (formula_of p T n)=
  formula_of (substitute s p) (subst_term s T) (subst_term s n).
Proof.
  induction p;intros;cbn [formula_of substitute subst_formula];rewrite ?member_subst,?IHp1,?IHp2;
    try reflexivity;cbn [BAll BEx subst_formula subst_term];rewrite IHp,!lift_shift;reflexivity.
Qed.
Lemma formula_bounded p (H:bounded_expression p) : forall T n,bounded (formula_of p T n).
Proof.
  induction H;intros;cbn [formula_of].
  - exact H.
  - apply bounded_and;[constructor|apply ArithmeticBoundedDigits.digit_bounded].
  - apply bounded_and;auto.
  - apply bounded_or;auto.
  - apply bounded_all;auto.
  - apply bounded_ex;auto.
Qed.
Lemma rename_bounded_expression p (H:bounded_expression p) : forall f,bounded_expression (rename f p).
Proof. induction H;intro f;cbn [rename];constructor;auto;apply rename_bounded,H. Qed.
Lemma substitute_bounded_expression p (H:bounded_expression p) : forall s,bounded_expression (substitute s p).
Proof. induction H;intro sigma;cbn [substitute];constructor;auto;apply substitution_bounded,H. Qed.
End ArithmeticPositiveSyntax.
Print Assumptions ArithmeticPositiveSyntax.formula_bounded.
Print Assumptions ArithmeticPositiveSyntax.formula_subst.
