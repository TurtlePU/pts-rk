(** At matching application or binder sources, injectivity synchronizes
    the exact two original child labels before applying bounded induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticFactTransport ArithmeticPairDeductions ArithmeticBinaryConstructors ArithmeticLiftedPassConstructors ArithmeticLiftedPassComparisonSyntax.
Module ArithmeticLiftedPassComparisonChildren.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLiftedPassConstructors.ArithmeticLiftedPassConstructors ArithmeticLiftedPassComparisonSyntax.ArithmeticLiftedPassComparisonSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Definition scoped (binder:bool) n:=if binder then Succ n else n.
Definition label (s:fs) h:=pair h (pair (s 3)(s 4)).
Definition both G p t (s r:fs) tag binder x y F a V b (I:derives G (prior p t))
 (S:derives G (Eq (binary tag (s 1)(s 2)) t))(N:derives G (Eq (s 0)(r 0)))
 (T:derives G (Eq (binary tag (s 1)(s 2))(binary tag (r 1)(r 2))))(E:derives G (Eq (label s x)(label r y)))
 (L:derives G (seen p (s 0)(s 1)(s 3) F a))(R:derives G (seen (other p)(r 0)(r 1)(r 3) V b))
 (U:derives G (seen p (scoped binder (s 0))(s 2)(s 4)(s 8)(s 10)))(W:derives G (seen (other p)(scoped binder (r 0))(r 2)(r 4)(r 8)(r 10))):
 derives G (And (equal F a V b)(equal (s 8)(s 10)(r 8)(r 10))).
Proof.
 assert (nn:derives G (Eq (scoped binder (s 0))(scoped binder (r 0)))) by (destruct binder;[apply successor|];exact N).
 pose proof (ArithmeticPairDeductions.second _ _ _ _ _ E) as children;apply and_intro.
 - eapply child;[exact I|eapply right_equality;[exact S|apply first_bound]|exact L|].
   eapply ArithmeticFactTransport.transport;[|exact R];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;first [exact N|eapply binary_first;exact T|eapply ArithmeticPairDeductions.first;exact children]].
 - eapply child;[exact I|eapply right_equality;[exact S|apply second_bound]|exact U|].
   eapply ArithmeticFactTransport.transport;[|exact W];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;first [exact nn|eapply binary_second;exact T|eapply ArithmeticPairDeductions.second;exact children]].
Defined.
End ArithmeticLiftedPassComparisonChildren.
Print Assumptions ArithmeticLiftedPassComparisonChildren.both.
