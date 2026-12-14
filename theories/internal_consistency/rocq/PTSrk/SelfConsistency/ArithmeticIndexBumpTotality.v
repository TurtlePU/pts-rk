(** The numeric insertion relation is total with a one-successor bound.
    Both alternatives and the bound are object-language EA deductions. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticIndexBump.
Module ArithmeticIndexBumpTotality.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticIndexBump.ArithmeticIndexBump.
Definition upper G k i j (H:derives G (bump k i j)) : derives G (Le j (Succ i)).
Proof.
  eapply or_elim;[exact H| |].
  - eapply left_equality;[apply symmetry;eapply and_right;apply here|apply successor_right,reflexive].
  - eapply left_equality;[apply symmetry;eapply and_right;apply here|apply reflexive].
Defined.
Definition output_equal G k i a b (E:derives G (Eq a b)) (H:derives G (bump k i a)) : derives G (bump k i b).
Proof.
  pose proof (eq_subst G a b (bump (shift_term k) (shift_term i) (Var 0))) as D.
  unfold inst in D;rewrite !bump_subst in D;cbn [subst_term replace_zero] in D;rewrite !instantiate_shift_term in D.
  exact (D E H).
Defined.
Definition bounded_output k i:=BEx (Succ i) (bump (shift_term k) (shift_term i) (Var 0)).
Lemma bounded_output_rename k i f : rename_formula f (bounded_output k i)=bounded_output (rename_term f k) (rename_term f i).
Proof. unfold bounded_output,BEx;cbn [rename_formula rename_term];rewrite bump_rename,!rename_shift;reflexivity. Qed.
Definition introduce G k i j (HB:derives G (Le j (Succ i))) (HF:derives G (bump k i j)) :
  derives G (bounded_output k i).
Proof.
  apply (ex_intro _ _ j);cbn [inst subst_formula subst_term replace_zero];rewrite bump_subst;
    cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption.
Defined.
Definition total G k i : derives G (bounded_output k i).
Proof.
  eapply or_elim;[apply (compare G k i)| |].
  - apply (introduce _ _ _ (Succ i));[apply reflexive|apply or_right,and_intro;[apply here|apply eq_reflexivity]].
  - apply (introduce _ _ _ i);[apply successor_right,reflexive|apply or_left,and_intro;[apply here|apply eq_reflexivity]].
Defined.
End ArithmeticIndexBumpTotality.
Print Assumptions ArithmeticIndexBumpTotality.upper.
Print Assumptions ArithmeticIndexBumpTotality.total.
