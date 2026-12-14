(** Quantitative integration: polynomial Shift capacity only multiplies an
    input logarithmic envelope by a fixed constant. It introduces no new
    tower level. All inequalities are deductions in the original EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticDigitBounds ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticShiftNodeEnvelopes ArithmeticPairSquaring ArithmeticScopePolynomialRecovery ArithmeticPolynomialShiftSyntax.
Module ArithmeticPolynomialShiftEnvelope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition below G e x y (HX:derives G (Le x y)) (HY:derives G (envelope e y)) : derives G (envelope e x).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact HX|exact HY]. Defined.
Definition square_pair G x : derives G (Le (ArithmeticPairSquaring.square x) (pair_term x x)).
Proof.
 eapply transitive;[apply ArithmeticProductComparison.monotone;apply extend_right|].
 unfold pair_term;eapply transitive;[apply extend_left|apply extend_right].
Defined.
Definition square G e x (HX:derives G (envelope e x)) : derives G (envelope (next e) (ArithmeticPairSquaring.square x)).
Proof. eapply below;[apply square_pair|apply pair_envelope;exact HX]. Defined.
Definition successor G e x (HX:derives G (envelope e x)) : derives G (envelope (next e) (Succ x)).
Proof. eapply below;[apply ArithmeticPairDeductions.left_bound|apply pair_envelope;exact HX]. Defined.
Definition sum G e x y (HX:derives G (envelope e x)) (HY:derives G (envelope e y)) : derives G (envelope (next e) (Add x y)).
Proof. eapply below;[apply forget_successor,ArithmeticShiftNodeEnvelopes.pair_sum|apply pair_envelope;assumption]. Defined.
Definition query G e n t (HE:derives G (Le (numeral 5) e))
 (HN:derives G (envelope e n)) (HT:derives G (envelope e t)) :
 derives G (envelope (level 6 e) (ArithmeticPolynomialShiftSyntax.query n t)).
Proof.
 unfold ArithmeticPolynomialShiftSyntax.query;apply sum.
 - change (derives G (envelope (level 4 (next e)) (invoke Shift [n;t;ArithmeticPairSquaring.square t]))).
   apply call_envelope;[eapply transitive;[exact HE|apply next_increases]|].
   split;[eapply enlarge;[apply next_increases|exact HN]|].
   split;[eapply enlarge;[apply next_increases|exact HT]|split;[apply square;exact HT|exact tt]].
 - eapply enlarge;[apply next_increases|].
   change (derives G (envelope (level 3 (next e)) (invoke Scope [Succ n;ArithmeticPairSquaring.square t]))).
   apply call_envelope;[eapply transitive;[exact HE|apply next_increases]|].
   split;[apply successor;exact HN|split;[apply square;exact HT|exact tt]].
Defined.
Definition capacity G e n t (HE:derives G (Le (numeral 5) e))
 (HN:derives G (envelope e n)) (HT:derives G (envelope e t)) :
 derives G (envelope (level 10 e) (ArithmeticPolynomialShiftSyntax.capacity n t)).
Proof.
 pose proof (query G e n t HE HN HT) as HD.
 unfold ArithmeticPolynomialShiftSyntax.capacity,ArithmeticScopePolynomialRecovery.capacity.
 change (derives G (envelope (next (level 3 (level 6 e)))
 (Add (ArithmeticPolynomialShiftSyntax.query n t) (invoke Natural [ArithmeticPolynomialShiftSyntax.query n t;ArithmeticPolynomialShiftSyntax.query n t])))).
 apply sum.
 - eapply enlarge;[apply level_increases|exact HD].
 - apply call_envelope;[eapply transitive;[exact HE|apply level_increases]|].
   split;[exact HD|split;[exact HD|exact tt]].
Defined.
Definition bound G e n t (HE:derives G (Le (numeral 5) e))
 (HN:derives G (envelope e n)) (HT:derives G (envelope e t)) :
 derives G (Le (ArithmeticPolynomialShiftSyntax.capacity n t) (Exp (level 10 e))).
Proof. eapply transitive;[apply extend_right|exact (capacity G e n t HE HN HT)]. Defined.
End ArithmeticPolynomialShiftEnvelope.
Print Assumptions ArithmeticPolynomialShiftEnvelope.capacity.
Print Assumptions ArithmeticPolynomialShiftEnvelope.bound.
