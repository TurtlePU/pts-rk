(** Both children of a written transitivity, and both the child derivation
    and the equation of a conversion, fit in the parent code together. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticOrderDeductions
 ArithmeticCallBounds ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticSuccessorDeductions
 ArithmeticDigitBounds ArithmeticEquality ArithmeticMultiplicationLaws.
From ManuscriptArithmeticTyping Require TypingProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Lemma both G p q : derives G (Le (Succ (Add p q)) (pair_term p q)).
Proof.
 unfold pair_term;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 eapply transitive;[|apply ArithmeticPairDeductions.tag_margin].
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticPairDeductions.square_lower.
Qed.
Lemma tail G p q : derives G (Le q (pair_term p q)).
Proof. apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound. Qed.
Lemma symmetry_child G p : derives G (Le (Succ p) (unary ESym p)).
Proof. apply ArithmeticPairDeductions.right_bound. Qed.
Lemma signed_children G p q : derives G (Le (Succ (Add p q)) (binary ETrans p q)).
Proof. eapply transitive;[apply both|apply tail]. Qed.
Lemma conversion G A B p e :
 derives G (Le (Succ (Add p e)) (TypingProgram.node CConversion [A;B;p;e])).
Proof.
 eapply transitive;[|apply tail]. cbn [codes].
 eapply transitive;[|apply tail]. eapply transitive;[|apply tail].
 eapply transitive;[|apply both]. apply ArithmeticSuccessorDeductions.successor_monotone,
 ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound.
Qed.
Lemma symmetry_child_bound G p q (E:derives G(Eq (unary ESym p) q)):derives G(Le (Succ p) q).
Proof. exact (right_equality _ _ _ _ E (symmetry_child G p)). Qed.
Lemma two G e p q (B:derives G(Le (Succ (Add p q)) e)) : derives G(Le (Succ p) e)*derives G(Le (Succ q) e).
Proof. split;eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone|exact B|apply ArithmeticSuccessorDeductions.successor_monotone|exact B];
 [apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Qed.
Definition sums G j p q e (B:derives G(Le (Succ (Add p q)) e)) :
 derives G(Le (Add (Add j p) q) (Add j e)) * derives G(Le (Add (Add j q) p) (Add j e)).
Proof.
 assert (pq:derives G(Le (Add p q) e)) by (apply ArithmeticCallBounds.forget_successor,B).
 split; eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticAdditionAssociativity.associative| |apply ArithmeticEquality.symmetry,ArithmeticAdditionAssociativity.associative|].
 - apply ArithmeticAdditionOrder.right_monotone,pq.
 - apply ArithmeticAdditionOrder.right_monotone; eapply left_equality;[apply ArithmeticAdditionOrder.commutative|exact pq].
Qed.
Print Assumptions conversion.
Print Assumptions signed_children.
Print Assumptions sums.
