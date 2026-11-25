(** Price contextual lifting of a partial sweep uniformly in the original
    term code. One syntax edge pays for both the new constructor and its
    actual three-field original-step query. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticMultiplicationLaws ArithmeticExponentLaws ArithmeticDigitBounds ArithmeticTreeCodes ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticReplacementCodeBudget ArithmeticAffineIterationEnvelope ArithmeticBinaryConstructors ArithmeticOriginalStepProgram.
Module ArithmeticGreedyWalkBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Local Abbreviation gain:=ArithmeticReplacementCodeBudget.gain.
Definition price V t:=ArithmeticAffineIterationEnvelope.value (numeral 12) (ArithmeticNumericEnvelopes.ambient V) t.
Definition region V t:=Exp(price V t).
Definition base G V t:derives G (Le (ArithmeticNumericEnvelopes.ambient V) (price V t)).
Proof. unfold price,ArithmeticAffineIterationEnvelope.value;apply ArithmeticReplacementCodeBudget.input_lower. Defined.
Definition small G V t:derives G (Le (numeral 5) (price V t)).
Proof. eapply transitive;[apply ArithmeticNumericEnvelopes.ambient_small|apply base]. Defined.
Definition member G V t s (S:derives G (Le s V)):derives G (Le s (region V t)).
Proof. eapply transitive;[exact S|];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|];eapply transitive;[exact (ArithmeticNumericEnvelopes.value_envelope G V)|apply ArithmeticExponentLaws.monotone,base]. Defined.
Definition monotone G V t u (H:derives G (Le t u)):derives G (Le (region V t) (region V u)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticAffineIterationEnvelope.monotone;exact H. Defined.
Definition padded G e x (Small:derives G (Le (numeral 5) e)) (X:derives G (Le x (Exp e))):derives G (envelope (gain Zero e) x).
Proof.
 assert (C:derives G (Le (numeral 16) (Exp e))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (small_literal G e 16 ltac:(lia) Small)]).
 eapply (enlarge G (Succ e) (gain Zero e) x);[change (derives G (Le (Succ e) (Mul (Succ e) (Exp Zero))));eapply right_equality;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticDigitBounds.product_lower;apply ArithmeticExponentLaws.lower]|].
 unfold envelope;eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|apply ArithmeticAdditionOrder.monotone;assumption].
Defined.
Definition mixed G e q a b (Small:derives G (Le (numeral 5) e)) (A:derives G (envelope e a)) (B:derives G (envelope e b)):derives G (envelope (level 2 e) (binary (ArithmeticBinaryConstructors.tag q) a b)).
Proof. apply pair_envelope;[eapply enlarge;[apply next_increases|apply small_literal;[destruct q;cbn;lia|exact Small]]|apply pair_envelope;assumption]. Defined.
Definition next_level G e:derives G (Le (level 4 (level 2 (gain Zero e))) (gain (numeral 12) e)).
Proof.
 change (derives G (Le (level 2 (level 2 (level 2 (gain Zero e)))) (gain (numeral 12) e))).
 eapply transitive;[apply level_monotone,level_monotone,ArithmeticReplacementCodeBudget.binary_gain|].
 eapply transitive;[apply level_monotone,ArithmeticReplacementCodeBudget.binary_gain|apply ArithmeticReplacementCodeBudget.binary_gain].
Defined.
Definition reserve G V a t (D:derives G (Le (Succ a) t)):derives G (Le (level 4 (level 2 (gain Zero (price V a)))) (price V t)).
Proof. eapply transitive;[apply next_level|];eapply transitive;[apply ArithmeticAffineIterationEnvelope.step|apply ArithmeticAffineIterationEnvelope.monotone;exact D]. Defined.
Definition room G V a t n x y (D:derives G (Le (Succ a) t)) (N:derives G (Le n (region V a)))
 (X:derives G (envelope (level 2 (gain Zero (price V a))) x)) (Y:derives G (envelope (level 2 (gain Zero (price V a))) y)):
 derives G (Le (ArithmeticOriginalStepProgram.query n x y) (region V t)).
Proof.
 eapply transitive;[|apply ArithmeticExponentLaws.monotone;exact (reserve G V a t D)].
 apply call_bound;[eapply transitive;[exact (small G V a)|eapply transitive;[apply ArithmeticReplacementCodeBudget.input_lower|apply level_increases]]|].
 split;[eapply enlarge;[apply level_increases|eapply padded;[apply small|exact N]]|split;[exact X|split;[exact Y|exact tt]]].
Defined.
End ArithmeticGreedyWalkBudget.
Print Assumptions ArithmeticGreedyWalkBudget.room.
