(** A single count allowance for all accepted contextual contractions in a
    literal history. Its dependence on history length is elementary. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticTermTowerBounds ArithmeticAffineIterationEnvelope ArithmeticReplacementCodeBudget ArithmeticStandardExtensionBudget ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOriginalStepProgram.
Module ArithmeticGreedyStandardCount.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition count V i:=ArithmeticAffineIterationEnvelope.value (Succ V) Zero i.
Definition growth G V s j i (S:derives G (Le s V)) (J:derives G (Le j (count V i))):derives G (Le (ArithmeticStandardExtensionBudget.one_step s j) (count V (Succ i))).
Proof.
 assert (eq:derives G (Eq (Mul (Succ j) (Succ V)) (Succ (Add (Mul (Succ j) V) j)))) by (eapply transitivity;[apply arithmetic,multiplication_successor|apply arithmetic,addition_successor]).
 assert (h:derives G (Le (Succ (Mul s j)) (Mul (Succ j) (Succ V)))).
 { eapply right_equality;[apply symmetry;exact eq|apply successor_monotone;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];eapply left_equality;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticProductComparison.monotone;[apply successor_right,reflexive|exact S]]]. }
 eapply transitive;[exact h|];eapply (transitive _ _ (ArithmeticReplacementCodeBudget.gain (Succ V) j));[change (derives G (Le (Mul (Succ j) (Succ V)) (ArithmeticReplacementCodeBudget.gain (Succ V) j)));apply ArithmeticProductComparison.monotone;[apply reflexive|exact (ArithmeticTermTowerBounds.increasing 1 G (Succ V))]|].
 eapply transitive;[apply ArithmeticReplacementCodeBudget.input_monotone;exact J|apply ArithmeticAffineIterationEnvelope.step].
Defined.
Definition embed G W R V Q B U P n x y (W0:derives G (Le W B)) (V0:derives G (Le V B))
 (M:derives G (model W R (Succ W))) (N:derives G (model B U (Succ B))) (S:derives G (ArithmeticOriginalStepProgram.model V R (Succ W) Q)) (T:derives G (ArithmeticOriginalStepProgram.model B U (Succ B) P)) (F:derives G (ArithmeticOriginalStepProgram.fact V Q n x y)):derives G (ArithmeticOriginalStepProgram.fact B P n x y).
Proof. apply and_intro;[eapply transitive;[eapply and_left;exact F|apply successor_monotone;exact V0]|].
 eapply ArithmeticPositiveMonotonicity.use_included;[eapply (ArithmeticRelativeModelCarrier.included_models _ ArithmeticOriginalStepProgram.program V B R (Succ W) U (Succ B) Q P);[exact V0|apply successor_monotone;exact W0|exact (ArithmeticModelCarrier.original_included _ _ _ _ _ W0 M N)|exact S|exact T]|eapply and_left;exact F|eapply and_right;exact F].
Defined.
End ArithmeticGreedyStandardCount.
Print Assumptions ArithmeticGreedyStandardCount.growth.
