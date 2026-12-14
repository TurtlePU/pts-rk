(** Concatenate a retained prefix and the action suffix after a root beta.
    A later pass appends a zero digit; a later substitution appends its full
    coded action at the correct place in both the suffix and the total word. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticAdditionAssociativity ArithmeticMultiplicationLaws ArithmeticExponentLaws ArithmeticOccurrenceRoutes ArithmeticTableAppend.
Module ArithmeticOccurrenceWordSuffix.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation ap:=ArithmeticOccurrenceRoutes.append.
Definition join b k w s:=Add w (Mul (Exp(Mul b k)) s).
Definition matches b k prefix e suffix d word:=And (Eq d (Add k e))(Eq word (join b k prefix suffix)).
Definition start G b k w:derives G (matches b k w Zero Zero k w).
Proof. apply and_intro;[apply symmetry,arithmetic,addition_zero|apply symmetry;unfold join;eapply transitivity;[apply addition_right,arithmetic,multiplication_zero|apply arithmetic,addition_zero]]. Defined.
Definition length G k e d (E:derives G (Eq d (Add k e))):derives G (Eq (Succ d)(Add k (Succ e))).
Proof. eapply transitivity;[apply successor;exact E|apply symmetry,arithmetic,addition_successor]. Defined.
Definition pass G b k p e s d w (M:derives G (matches b k p e s d w)):derives G (matches b k p (Succ e) s (Succ d) w).
Proof. apply and_intro;[apply length;eapply and_left;exact M|eapply and_right;exact M]. Defined.
Theorem copy G b k p e s d w u x z (M:derives G (matches b k p e s d w)):derives G (matches b k p (Succ e)(ap b e s u x z)(Succ d)(ap b d w u x z)).
Proof.
 apply and_intro;[apply length;eapply and_left;exact M|]. unfold ap,ArithmeticTableAppend.append,join.
 assert (scale:derives G (Eq (Exp(Mul b d))(Mul (Exp(Mul b k))(Exp(Mul b e))))) by (eapply transitivity;[apply exponential,multiplication_right;eapply and_left;exact M|];eapply transitivity;[apply exponential,ArithmeticMultiplicationLaws.distribute_right|apply ArithmeticExponentLaws.sum]).
 eapply transitivity;[apply addition;[eapply and_right;exact M|apply multiplication_left;exact scale]|].
 eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 apply addition_right;eapply transitivity;[apply addition_right,ArithmeticMultiplicationLaws.associative|apply symmetry,ArithmeticMultiplicationLaws.distribute_right].
Qed.
End ArithmeticOccurrenceWordSuffix.
Print Assumptions ArithmeticOccurrenceWordSuffix.copy.
