(** Squaring commutes with an upper bound on the ORIGINAL polynomial
    pairing. These are object-language EA deductions, not native inequalities. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax
 ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticPairDeductions ArithmeticPaddedPairBounds
 ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticStructuralCallBounds
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNumeralDeductions.
Module ArithmeticPairSquaring.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition square t:=Mul t t.
Lemma square_rename t f : rename_term f (square t)=square (rename_term f t).
Proof. reflexivity. Qed.
Lemma square_subst t f : subst_term f (square t)=square (subst_term f t).
Proof. reflexivity. Qed.
Definition monotone G a b (H:derives G (Le a b)) : derives G (Le (square a) (square b)).
Proof. apply ArithmeticProductComparison.monotone;exact H. Defined.
Definition lower G a : derives G (Le a (square a)).
Proof. apply ArithmeticPairDeductions.square_lower. Defined.
Definition pair G a b : derives G (Le (pair_term (square a) (square b)) (square (pair_term a b))).
Proof.
 unfold pair_term.
 eapply transitive with (t:=Add (Add (square (numeral 32)) (square (square (Add a b)))) (square a)).
 - apply ArithmeticAdditionOrder.left_monotone,ArithmeticAdditionOrder.monotone.
   + apply lower.
   + apply monotone,ArithmeticPaddedPairBounds.sum_squares.
 - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,ArithmeticPaddedPairBounds.sum_squares|].
   apply ArithmeticPaddedPairBounds.sum_squares.
Defined.
Definition unary G tag a : derives G (Le (unary tag (square a)) (square (unary tag a))).
Proof.
 unfold unary;eapply transitive;[apply ArithmeticStructuralCallBounds.pair_monotone;[apply lower|apply reflexive]|apply pair].
Defined.
Definition binary G tag a b : derives G
 (Le (ArithmeticCheckerProgram.binary tag (square a) (square b))
 (square (ArithmeticCheckerProgram.binary tag a b))).
Proof.
 unfold ArithmeticCheckerProgram.binary;eapply transitive;[|apply unary].
 unfold ArithmeticCheckerProgram.unary;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply pair].
Defined.
Definition unary_bound G tag a b (H:derives G (Le b (square a))) :
 derives G (Le (ArithmeticCheckerProgram.unary tag b) (square (ArithmeticCheckerProgram.unary tag a))).
Proof.
 eapply transitive;[unfold ArithmeticCheckerProgram.unary;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|exact H]|apply unary].
Defined.
Definition binary_bound G tag a b x y
 (HX:derives G (Le x (square a))) (HY:derives G (Le y (square b))) :
 derives G (Le (ArithmeticCheckerProgram.binary tag x y) (square (ArithmeticCheckerProgram.binary tag a b))).
Proof.
 eapply transitive with (t:=ArithmeticCheckerProgram.binary tag (square a) (square b)).
 - unfold ArithmeticCheckerProgram.binary,ArithmeticCheckerProgram.unary;
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;assumption].
 - apply binary.
Defined.
Definition changed_tag G a b x y (HT:derives G (Le b (square a)))
 (HX:derives G (Le y (square x))) : derives G (Le (pair_term b y) (square (pair_term a x))).
Proof. eapply transitive with (t:=pair_term (square a) (square x));
 [apply ArithmeticStructuralCallBounds.pair_monotone;assumption|apply pair]. Defined.
End ArithmeticPairSquaring.
Print Assumptions ArithmeticPairSquaring.pair.
Print Assumptions ArithmeticPairSquaring.binary_bound.
