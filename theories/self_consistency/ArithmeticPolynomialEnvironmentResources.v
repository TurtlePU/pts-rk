(** Environment lifting consumes a fixed affine logarithmic allowance.
    Input-query recovery retains this polynomial bound in the same worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCallSyntax ArithmeticCheckerProgram
 ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticHereditaryProgram ArithmeticPairSquaring
 ArithmeticPolynomialShiftEnvelope ArithmeticPolynomialEnvironmentBounds ArithmeticFixedPolynomialEnvironmentShift.
Module ArithmeticPolynomialEnvironmentResources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition original G e C (HE:derives G (Le (numeral 5) e)) (HC:derives G (envelope e C)) :
 derives G (envelope (level 10 e) (ArithmeticPolynomialEnvironmentBounds.original C)).
Proof. exact (ArithmeticPolynomialShiftEnvelope.capacity G e C C HE HC HC). Defined.
Definition worker G e C (HE:derives G (Le (numeral 5) e)) (HC:derives G (envelope e C)) :
 derives G (envelope (level 6 e) (ArithmeticPolynomialEnvironmentBounds.worker C)).
Proof.
 unfold ArithmeticPolynomialEnvironmentBounds.worker;apply ArithmeticPolynomialShiftEnvelope.sum.
 - eapply enlarge;[apply next_increases|].
   change (derives G (envelope (level 3 (next e)) (query EnvShift [C;ArithmeticPairSquaring.square C]))).
   apply call_envelope;[eapply transitive;[exact HE|apply next_increases]|].
   split;[eapply enlarge;[apply next_increases|exact HC]|split;[apply ArithmeticPolynomialShiftEnvelope.square;exact HC|exact tt]].
 - change (derives G (envelope (level 4 (next e)) (query EnvScope [Succ C;C;ArithmeticPairSquaring.square C]))).
   apply call_envelope;[eapply transitive;[exact HE|apply next_increases]|].
   split;[apply ArithmeticPolynomialShiftEnvelope.successor;exact HC|].
   split;[eapply enlarge;[apply next_increases|exact HC]|split;[apply ArithmeticPolynomialShiftEnvelope.square;exact HC|exact tt]].
Defined.
Definition seed G e n k E (HE:derives G (Le (numeral 5) e))
 (HN:derives G (envelope e n)) (HK:derives G (envelope e k)) (HC:derives G (envelope e E)) :
 derives G (envelope (level 4 e) (ArithmeticFixedPolynomialEnvironmentShift.seed n k E)).
Proof. apply call_envelope;[exact HE|exact (HN,(HK,(HC,tt)))]. Defined.
Definition fixed_original G e n k E (HE:derives G (Le (numeral 5) e))
 (HN:derives G (envelope e n)) (HK:derives G (envelope e k)) (HC:derives G (envelope e E)) :
 derives G (Le (ArithmeticFixedPolynomialEnvironmentShift.original_capacity n k E) (Exp (level 14 e))).
Proof.
 eapply transitive with (t:=Add (ArithmeticFixedPolynomialEnvironmentShift.original_capacity n k E) (numeral 16));[apply extend_right|].
 change (derives G (envelope (level 10 (level 4 e)) (ArithmeticPolynomialEnvironmentBounds.original (ArithmeticFixedPolynomialEnvironmentShift.seed n k E)))).
 apply original;[eapply transitive;[exact HE|apply level_increases]|exact (seed G e n k E HE HN HK HC)].
Defined.
Definition fixed_worker G e n k E (HE:derives G (Le (numeral 5) e))
 (HN:derives G (envelope e n)) (HK:derives G (envelope e k)) (HC:derives G (envelope e E)) :
 derives G (Le (ArithmeticFixedPolynomialEnvironmentShift.worker_capacity n k E) (Exp (level 10 e))).
Proof.
 eapply transitive with (t:=Add (ArithmeticFixedPolynomialEnvironmentShift.worker_capacity n k E) (numeral 16));[apply extend_right|].
 change (derives G (envelope (level 6 (level 4 e)) (ArithmeticPolynomialEnvironmentBounds.worker (ArithmeticFixedPolynomialEnvironmentShift.seed n k E)))).
 apply worker;[eapply transitive;[exact HE|apply level_increases]|exact (seed G e n k E HE HN HK HC)].
Defined.
End ArithmeticPolynomialEnvironmentResources.
Print Assumptions ArithmeticPolynomialEnvironmentResources.fixed_original.
Print Assumptions ArithmeticPolynomialEnvironmentResources.fixed_worker.
