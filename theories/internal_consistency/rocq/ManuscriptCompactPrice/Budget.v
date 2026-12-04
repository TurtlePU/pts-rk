(** Pay for successive telescope extensions along the original physical proof.
    A child costs at most eight nested pairs, including the operator product. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticTermTowerBounds ArithmeticAdditionCancellation
 ArithmeticAdditionAssociativity ArithmeticDigitBounds ArithmeticCallBounds ArithmeticExponentLaws
 ArithmeticSuccessorDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticNumeralDeductions
 ArithmeticProductComparison ArithmeticCheckerProgram ArithmeticTowerFixedIteration ArithmeticNumeralExponent.
From ManuscriptPassCertificateCost Require Double Physical.
From ManuscriptArithmeticDecoration Require Storage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation le G x y := (derives G(Le x y)).
Definition height z j := Add (Add (numeral 3) z) (Mul (numeral 64) j).
Definition price z j := Double.ceiling (height z j).
Definition ceiling z := price z z.
Definition layer i z j := Double.ceiling (Storage.steps i (height z j)).
Lemma seed G z : le G z (price z Zero).
Proof.
 eapply transitive;[|apply (ArithmeticTermTowerBounds.increasing 2)].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Lemma limit G z j (h:le G j z) : le G (price z j) (ceiling z).
Proof. apply Double.mono,ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.monotone;[apply reflexive|exact h]. Qed.
Lemma fixed_height G z : le G (ceiling z) (ArithmeticTermTowerBounds.iterate 80 z).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (ceiling(Var 0)) G (fun _=>z) z (fun _=>reflexive _ _)) as P.
 change (derives G(Le(ceiling z)(ArithmeticTermTowerBounds.iterate(ArithmeticTermTowerBounds.height(ceiling(Var 0)))z))) in P.
 eapply transitive;[exact P|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Lemma step G z j : derives G(Eq(height z(Succ j))(Storage.steps 64(height z j))).
Proof.
 unfold height;eapply transitivity;[apply addition_right,arithmetic,multiplication_successor|].
 eapply transitivity;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 apply symmetry,ArithmeticTowerFixedIteration.advance_add.
Qed.
Lemma layer_le G z j i k (small:i<=k) : le G (layer i z j)(layer k z j).
Proof.
 unfold layer;apply Double.mono.
 revert i small;induction k;intros [|i] small;try lia;try apply reflexive;
 [apply Physical.steps_grow|apply ArithmeticSuccessorDeductions.successor_monotone,IHk;lia].
Qed.
Lemma next G z j i x (small:i<=64) (h:le G x(layer i z j)):le G x(price z(Succ j)).
Proof.
 eapply transitive;[exact h|];eapply transitive;[exact(layer_le _ _ _ _ _ small)|].
 apply right_equality with (t:=layer 64 z j);[apply exponential,exponential,symmetry,step|apply reflexive].
Qed.
Lemma atom_fits G z j t : le G (atom t)(price z j).
Proof.
 eapply transitive with(t:=numeral 32);[apply ArithmeticNumeralDeductions.order;pose proof(tag_bound t);lia|].
 eapply transitive;[exact(Double.tiny G Zero)|];apply Double.mono.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Lemma pair_layer G z j i x y (left:le G x(layer i z j))(right:le G y(layer i z j)):
 le G (pair_term x y)(layer (7+i) z j).
Proof. apply Double.join;assumption. Qed.
