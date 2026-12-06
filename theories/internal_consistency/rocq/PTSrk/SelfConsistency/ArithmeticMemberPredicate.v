(** Finite table membership as a predicate-valued positive interpretation. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticPositiveSyntax
  ArithmeticPositiveInterpretation.
Module ArithmeticMemberPredicate.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveInterpretation.ArithmeticPositiveInterpretation.
Definition predicate T:=member (shift_term T) (Var 0).
Lemma instance T t : inst t (predicate T)=member T t.
Proof. unfold predicate,inst;rewrite member_subst;cbn [subst_term replace_zero];rewrite instantiate_shift_term;reflexivity. Qed.
Lemma rename T f : rename_formula (lift_rename f) (predicate T)=predicate (rename_term f T).
Proof. unfold predicate;rewrite member_rename,rename_shift;reflexivity. Qed.
Lemma insert_predicate T : insert (predicate T)=predicate (shift_term T).
Proof. apply rename. Qed.
Lemma interpretation p : forall T n,interpret p (predicate T) n=formula_of p T n.
Proof. induction p;intros;cbn [interpret formula_of];rewrite ?instance,?IHp1,?IHp2;try reflexivity;
  rewrite insert_predicate,IHp;reflexivity. Qed.
End ArithmeticMemberPredicate.
Print Assumptions ArithmeticMemberPredicate.interpretation.
