(** A fixed affine-exponential step cost iterates within one elementary
    expression. Neither the step count nor an ambient code becomes a tower height. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticMultiplicationLaws
 ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticExponentLaws
 ArithmeticDigitBounds ArithmeticCallBounds ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope ArithmeticStandardExtensionBudget ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticCountedForwardTransitionSyntax.
Module ArithmeticForwardWorkEnvelope.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Import ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition one_step G A u j (HU:derives G (Le u A)) :
 derives G (Le (ArithmeticStandardExtensionBudget.one_step u j) (ArithmeticReplacementCodeBudget.gain A j)).
Proof.
 unfold ArithmeticStandardExtensionBudget.one_step,ArithmeticReplacementCodeBudget.gain.
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.successor_left|].
 apply ArithmeticAdditionOrder.monotone.
 - eapply left_equality;[apply ArithmeticMultiplicationLaws.commutative|].
   apply ArithmeticMultiplicationOrder.right_monotone;eapply transitive;[exact HU|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 - eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticOrderDeductions.zero|apply ArithmeticExponentLaws.lower].
Defined.
Definition advance G A e p u j b (HU:derives G (Le u A))
 (HJ:derives G (Le j (ArithmeticAffineIterationEnvelope.value A e p)))
 (HB:derives G (Le b (ArithmeticStandardExtensionBudget.one_step u j))) :
 derives G (Le b (ArithmeticAffineIterationEnvelope.value A e (Succ p))).
Proof.
 eapply transitive;[exact HB|].
 eapply transitive;[apply one_step;exact HU|].
 eapply transitive;[apply ArithmeticReplacementCodeBudget.input_monotone;exact HJ|apply ArithmeticAffineIterationEnvelope.step].
Defined.
Definition ceiling G A e p I j (HP:derives G (Le p I))
 (HJ:derives G (Le j (ArithmeticAffineIterationEnvelope.value A e p))) :
 derives G (Le j (Exp (Add (Succ e) (Mul (Succ A) I)))).
Proof. eapply transitive;[exact HJ|].
 eapply transitive;[apply ArithmeticAffineIterationEnvelope.monotone;exact HP|apply ArithmeticAffineIterationEnvelope.elementary]. Defined.
Definition transition G A e p B n t i c j u R N H S Q s v a b
 (HU:derives G (Le u A)) (HJ:derives G (Le j (ArithmeticAffineIterationEnvelope.value A e p)))
 (HT:derives G (ArithmeticCountedForwardTransitionSyntax.point B n t i c j u R N H S Q s v a b)) :
 derives G (Le b (ArithmeticAffineIterationEnvelope.value A e (Succ p))).
Proof. eapply advance;[exact HU|exact HJ|eapply and_right;exact HT]. Defined.
End ArithmeticForwardWorkEnvelope.
Print Assumptions ArithmeticForwardWorkEnvelope.one_step.
Print Assumptions ArithmeticForwardWorkEnvelope.advance.
Print Assumptions ArithmeticForwardWorkEnvelope.transition.
