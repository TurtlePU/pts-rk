(** The original variable constructor absorbs both exceptional small numeral
    cases. No extra finite-model capacity is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNaturalFunctionality ArithmeticNaturalInjectivity
 ArithmeticPositiveChildCodes ArithmeticPositiveSuccessor ArithmeticSuccessorCodeBounds
 ArithmeticPairSquaring ArithmeticCallCongruence.
Module ArithmeticNaturalSuccessorBound.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNaturalFunctionality.ArithmeticNaturalFunctionality ArithmeticCallCongruence.ArithmeticCallCongruence.
Definition positive_successor G W T b n (HM:derives G (model W T (Succ W)))
 (HF:derives G (fact T (Succ W) Natural [b;Succ n])) :
 derives G (fact T (Succ W) Positive [b;Succ n]).
Proof.
 eapply or_elim;[exact (natural_view G W T (Succ W) b (Succ n) HM HF)| |apply here].
 apply false_elim;eapply imp_elim;[apply arithmetic,successor_nonzero|eapply and_right;apply here].
Defined.
Definition zero_case G W T a n b (HM:derives G (model W T (Succ W)))
 (HA:derives G (Eq a Zero)) (HN:derives G (Eq n Zero))
 (HF:derives G (fact T (Succ W) Positive [b;Succ n])) : derives G
 (Le (unary TVar b) (ArithmeticPairSquaring.square (unary TVar a))).
Proof.
 assert (HB:derives G (Eq b (Succ Zero))).
 { eapply ArithmeticPositiveChildCodes.one_code;[exact HM|].
   eapply two_equal;[apply eq_reflexivity|apply successor;exact HN|exact HF]. }
 eapply left_equality;[unfold unary;apply pair_equal;[apply eq_reflexivity|apply symmetry;exact HB]|].
 eapply right_equality;[apply multiplication;(unfold unary;apply pair_equal;
 [apply eq_reflexivity|apply symmetry;exact HA])|apply ArithmeticSuccessorCodeBounds.zero_variable].
Defined.
Definition bound G W T a n b (HM:derives G (model W T (Succ W)))
 (HA:derives G (fact T (Succ W) Natural [a;n]))
 (HB:derives G (fact T (Succ W) Natural [b;Succ n])) : derives G
 (Le (unary TVar b) (ArithmeticPairSquaring.square (unary TVar a))).
Proof.
 pose proof (positive_successor G W T b n HM HB) as HP.
 eapply or_elim;[exact (natural_view G W T (Succ W) a n HM HA)| |].
 - eapply zero_case;[apply under;exact HM|eapply and_left;apply here|eapply and_right;apply here|apply under;exact HP].
 - apply ArithmeticSuccessorCodeBounds.variable;eapply ArithmeticPositiveSuccessor.bound;
   [apply under;exact HM|apply here|apply under;exact HP].
Defined.
End ArithmeticNaturalSuccessorBound.
Print Assumptions ArithmeticNaturalSuccessorBound.bound.
