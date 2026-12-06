(** Inside EA the original cubic normalization budget fits below half of
    the actual binary input. Exponentiation uses the primitive EA exponent.
    The constants 2048 and 8192 are written as powers to keep proofs small. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionAssociativity ArithmeticAdditionOrder
 ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticExponentLaws ArithmeticHalvingDeductions
 ArithmeticHalvingOrder ArithmeticFormulaActions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticQuarterGrowth.
Module ArithmeticCutCubicHeight.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticHalvingDeductions.ArithmeticHalvingDeductions
 ArithmeticQuarterGrowth.ArithmeticQuarterGrowth.
Definition cube x:=Mul x (Mul x x).
Definition height l:=Add (Mul (Exp (numeral 11)) (cube (Succ l))) (Exp (numeral 13)).
Local Definition product_le G a b c d (H:derives G (Le a c)) (K:derives G (Le b d)) :
 derives G (Le (Mul a b) (Mul c d)).
Proof.
 eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticMultiplicationOrder.right_monotone;exact K|].
 eapply left_equality;[apply ArithmeticMultiplicationLaws.commutative|].
 eapply right_equality;[apply ArithmeticMultiplicationLaws.commutative|].
 apply ArithmeticMultiplicationOrder.right_monotone;exact H.
Defined.
Local Definition cube_le G x y (H:derives G (Le x y)) : derives G (Le (cube x) (cube y)).
Proof. apply product_le;[exact H|apply product_le;exact H]. Defined.
Local Definition scale G x : derives G (Eq (four (Mul (Exp (numeral 13)) x)) (Mul (Exp (numeral 15)) x)).
Proof.
 eapply transitivity;[apply addition;apply symmetry,ArithmeticMultiplicationLaws.distribute_left|].
 eapply transitivity;[apply symmetry,ArithmeticMultiplicationLaws.distribute_left|].
 apply multiplication_left,symmetry.
 eapply transitivity;[apply arithmetic,exponent_successor|apply addition;apply arithmetic,exponent_successor].
Defined.
Local Definition weight G l : derives G (Le (twice (height l)) (Mul (Exp (numeral 15)) (cube (Succ l)))).
Proof.
 set (Y:=Mul (Exp (numeral 13)) (cube (Succ l))).
 assert (one:derives G (Le (Succ Zero) (cube (Succ l)))).
 { eapply left_equality;[|apply cube_le,successor_monotone,zero].
   eapply transitivity;[apply multiplication_right,ArithmeticMultiplicationLaws.one_right|apply ArithmeticMultiplicationLaws.one_right]. }
 assert (small:derives G (Le (height l) (twice Y))).
 { apply ArithmeticAdditionOrder.monotone.
   - apply product_le;[apply ArithmeticExponentLaws.monotone,numeral_order;lia|apply reflexive].
   - eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|].
     apply ArithmeticMultiplicationOrder.right_monotone;exact one. }
 eapply right_equality;[apply scale|apply ArithmeticAdditionOrder.monotone;exact small].
Defined.
Local Definition fourth G q : derives G (Eq (Mul (Exp q) (cube (Exp q))) (Exp (four q))).
Proof.
 unfold cube,four,twice.
 eapply transitivity;[apply multiplication_right,multiplication_right,symmetry,ArithmeticExponentLaws.sum|].
 eapply transitivity;[apply multiplication_right,symmetry,ArithmeticExponentLaws.sum|].
 eapply transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
 apply exponential,symmetry,ArithmeticAdditionAssociativity.associative.
Defined.
Definition quarters_bound G l k q (K:derives G (half l k)) (Q:derives G (half k q))
 (large:derives G (Le (numeral 64) l)) : derives G (Le (twice (height l)) (Exp l)).
Proof.
 pose proof (quarters G l k q K Q large) as D.
 eapply ArithmeticOrderDeductions.transitive;[apply weight|].
 eapply ArithmeticOrderDeductions.transitive;[|apply ArithmeticExponentLaws.monotone;eapply and_left;eapply and_right;exact D].
 eapply right_equality;[apply fourth|]. apply product_le.
 - apply ArithmeticExponentLaws.monotone;eapply ArithmeticOrderDeductions.transitive;[apply (numeral_order 15 16);lia|eapply and_left;exact D].
 - apply cube_le;eapply and_right;eapply and_right;exact D.
Defined.
Definition double_weight G l (large:derives G (Le (numeral 64) l)) :
 derives G (Le (twice (height l)) (Exp l)).
Proof.
 pose proof (renaming _ _ S large) as L1.
 eapply ex_elim;[exact (all_elim G _ l (closed G _ total_all))|].
 match goal with |-derives (?F::?C) _=>
   pose proof (and_right _ _ _ (here C F)) as H;
   pose proof (renaming _ _ S H) as K;pose proof (renaming _ _ S (under C F _ L1)) as L2 end.
 eapply ex_elim;[apply (ArithmeticHalvingDeductions.total _ 0)|].
 conclusion (Le (twice (height (shift_term (shift_term l)))) (Exp (shift_term (shift_term l)))).
 eapply (quarters_bound _ _ (Var 1) (Var 0));[apply under;exact K|eapply and_right;apply here|apply under;exact L2].
Defined.
Definition below_half G l p h (large:derives G (Le (numeral 64) l))
 (bits:derives G (Le (Exp l) p)) (H:derives G (half p h)) : derives G (Le (height l) h).
Proof.
 apply ArithmeticHalvingOrder.double_cancel;eapply ArithmeticOrderDeductions.transitive;[apply double_weight;exact large|].
 eapply ArithmeticOrderDeductions.transitive;[exact bits|apply ArithmeticHalvingOrder.upper,H].
Defined.
End ArithmeticCutCubicHeight.
Print Assumptions ArithmeticCutCubicHeight.double_weight.
Print Assumptions ArithmeticCutCubicHeight.below_half.
