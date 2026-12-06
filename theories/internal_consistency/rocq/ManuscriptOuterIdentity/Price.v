(** The old labeled key pays for reflexivity on the actual subject erasure. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticPairDeductions ArithmeticNumeralExponent ArithmeticNumeralDeductions
 ArithmeticExponentLaws ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticAdditionOrder
 ArithmeticProductComparison ArithmeticDigitBounds ArithmeticStructuralCallBounds ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassCertificateCost Require Double Composition.
From ManuscriptApplicationMargin Require Margin.
From ManuscriptPricedErasure Require Price.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G x y := (derives G(Le x y)).

Lemma written_floor G tag xs (bits:8<=Margin.bits xs):le G (numeral 256)(TypingProgram.node tag xs).
Proof.
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 eapply transitive;[|exact(Margin.floor G xs)].
 eapply left_equality;[exact(ArithmeticNumeralExponent.power 8 G)|].
 apply ArithmeticExponentLaws.monotone,ArithmeticNumeralDeductions.order;exact bits.
Qed.
Lemma source_floor G V H c marks (model:derives G(CertificateLabels.model V H))
 (row:derives G(CertificateLabels.row V H c marks)):le G (numeral 256)c.
Proof.
 eapply(LabelViews.inspect _ _ _ _ _ _ model row);intros k J f a m key label kids.
 eapply right_equality;[exact key|].
 destruct k;apply written_floor;vm_compute;lia.
Qed.
Lemma room G v c (floor:le G(numeral 256)c):
 le G (Storage.steps 7(ManuscriptPricedErasure.Price.height v))(Composition.weight v c).
Proof.
 eapply left_equality;[exact(Double.append 7 G _)|].
 unfold ManuscriptPricedErasure.Price.height.
 eapply transitive with(t:=Add(Mul(numeral 256)(Succ v))(numeral 256)).
 - apply ArithmeticAdditionOrder.right_monotone,ArithmeticNumeralDeductions.order;lia.
 - eapply left_equality;[apply arithmetic,multiplication_successor|].
   eapply left_equality;[apply ArithmeticMultiplicationLaws.commutative|].
   apply ArithmeticProductComparison.monotone.
   + eapply left_equality;[exact(Double.append 1 G (Succ v))|].
     eapply right_equality;[apply ArithmeticAdditionOrder.commutative|].
     apply ArithmeticAdditionOrder.right_monotone.
     change(le G(numeral 1)(numeral 8));apply ArithmeticNumeralDeductions.order;lia.
   + exact(transitive _ _ _ _ floor(successor_right _ _ _ (reflexive _ _))).
Qed.
Print Assumptions source_floor.
Print Assumptions room.
