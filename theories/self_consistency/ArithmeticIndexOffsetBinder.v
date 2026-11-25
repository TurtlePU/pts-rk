(** Numerical offset laws needed by context lookup under a binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticIndexOffset.
Module ArithmeticIndexOffsetBinder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticIndexOffset.ArithmeticIndexOffset.
Definition output_bound G k d i j (H:derives G (offset k d i j)) : derives G (Le j (Add i d)).
Proof.
 eapply or_elim;[exact H| |];eapply left_equality;
 [apply symmetry;eapply and_right;apply here|apply extend_right|apply symmetry;eapply and_right;apply here|apply reflexive].
Defined.
Definition zero G k d j (H:derives G (offset (Succ k) d Zero j)) : derives G (Eq j Zero).
Proof. eapply below_value;[apply successor_monotone,ArithmeticOrderDeductions.zero|exact H]. Defined.
Definition identity G k i j (H:derives G (offset k Zero i j)) : derives G (Eq j i).
Proof.
 eapply or_elim;[exact H|eapply and_right;apply here|].
 eapply transitivity;[eapply and_right;apply here|apply arithmetic,addition_zero].
Defined.
Definition successor G k d i j (H:derives G (offset k d i j)) :
 derives G (offset (Succ k) d (Succ i) (Succ j)).
Proof.
 eapply or_elim;[exact H|apply or_left,and_intro|apply or_right,and_intro].
 - apply successor_monotone;eapply and_left;apply here.
 - apply ArithmeticEquality.successor;eapply and_right;apply here.
 - apply successor_monotone;eapply and_left;apply here.
 - eapply transitivity;[apply ArithmeticEquality.successor;eapply and_right;apply here|apply symmetry,left_successor].
Defined.
Definition predecessor_result k d i j:=BEx (Add i d)
 (And (offset (shift_term k) (shift_term d) (shift_term i) (Var 0))
 (Eq (shift_term j) (Succ (Var 0)))).
Lemma predecessor_rename k d i j f : rename_formula f (predecessor_result k d i j)=
 predecessor_result (rename_term f k) (rename_term f d) (rename_term f i) (rename_term f j).
Proof. unfold predecessor_result,BEx;cbn [rename_formula rename_term];rewrite offset_rename,!rename_shift;reflexivity. Qed.
Definition introduce G k d i j u (HB:derives G (Le u (Add i d)))
 (HO:derives G (offset k d i u)) (HE:derives G (Eq j (Succ u))) :
 derives G (predecessor_result k d i j).
Proof.
 apply (ex_intro _ _ u);cbn [inst subst_formula subst_term replace_zero];rewrite offset_subst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term.
 apply and_intro;[exact HB|apply and_intro;assumption].
Defined.
Definition predecessor G k d i j (H:derives G (offset (Succ k) d (Succ i) j)) :
 derives G (predecessor_result k d i j).
Proof.
 eapply or_elim;[apply (compare G k i)| |].
 - eapply introduce with (u:=Add i d);[apply reflexive|apply or_right,and_intro;[apply here|apply eq_reflexivity]|].
   eapply transitivity;[eapply above_value;[apply successor_monotone,here|apply under;exact H]|apply left_successor].
 - eapply introduce with (u:=i);[apply extend_right|apply or_left,and_intro;[apply here|apply eq_reflexivity]|].
   eapply below_value;[apply successor_monotone,here|apply under;exact H].
Defined.
End ArithmeticIndexOffsetBinder.
Print Assumptions ArithmeticIndexOffsetBinder.predecessor.
