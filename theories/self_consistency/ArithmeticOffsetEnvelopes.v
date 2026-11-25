(** Rebase the existing quadratic and affine envelopes without a second history induction. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder
 ArithmeticProductComparison ArithmeticExponentLaws ArithmeticQuadraticEnvelope ArithmeticAffineIterationEnvelope
 ArithmeticReplacementCodeBudget ArithmeticDigitBounds ArithmeticCallBounds.
Module ArithmeticOffsetEnvelopes.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition node_seed b p:=Mul b (Exp p).
Lemma node_seed_rename b p rho : rename_term rho (node_seed b p)=node_seed (rename_term rho b) (rename_term rho p).
Proof. reflexivity. Qed.
Lemma node_seed_subst b p sigma : subst_term sigma (node_seed b p)=node_seed (subst_term sigma b) (subst_term sigma p).
Proof. reflexivity. Qed.
Definition node_composition G b p h : derives G
 (Eq (ArithmeticQuadraticEnvelope.value (node_seed b p) h) (ArithmeticQuadraticEnvelope.value b (Add p h))).
Proof.
 apply exponential;eapply transitivity;[apply ArithmeticMultiplicationLaws.associative|].
 apply multiplication_right,symmetry,ArithmeticExponentLaws.sum.
Defined.
Definition node_initial G b p : derives G
 (Eq (ArithmeticQuadraticEnvelope.value (node_seed b p) Zero) (ArithmeticQuadraticEnvelope.value b p)).
Proof. apply ArithmeticQuadraticEnvelope.initial. Defined.
Definition code_composition G a e q h : derives G
 (Le (ArithmeticAffineIterationEnvelope.value a (ArithmeticAffineIterationEnvelope.value a e q) h)
 (ArithmeticAffineIterationEnvelope.value a e (Succ (Add q h)))).
Proof.
 eapply transitive;[apply ArithmeticReplacementCodeBudget.compose|].
 apply ArithmeticReplacementCodeBudget.monotone.
 eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
 eapply left_equality;[apply successor,ArithmeticMultiplicationLaws.distribute_right|].
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 apply ArithmeticAdditionOrder.right_monotone,successor_monotone,zero.
Defined.
Definition node_ceiling G b p h J (HJ:derives G (Le (Add p h) J)) : derives G
 (Le (ArithmeticQuadraticEnvelope.value (node_seed b p) h) (ArithmeticQuadraticEnvelope.value b J)).
Proof. eapply left_equality;[apply symmetry,node_composition|apply ArithmeticQuadraticEnvelope.monotone;[apply reflexive|exact HJ]]. Defined.
Definition code_ceiling G a e q h L (HL:derives G (Le (Succ (Add q h)) L)) : derives G
 (Le (ArithmeticAffineIterationEnvelope.value a (ArithmeticAffineIterationEnvelope.value a e q) h)
 (ArithmeticAffineIterationEnvelope.value a e L)).
Proof. eapply transitive;[apply code_composition|apply ArithmeticAffineIterationEnvelope.monotone;exact HL]. Defined.
End ArithmeticOffsetEnvelopes.
Print Assumptions ArithmeticOffsetEnvelopes.node_composition.
Print Assumptions ArithmeticOffsetEnvelopes.code_composition.
