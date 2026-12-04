(** The accepted seven-field typing row itself pays for the smaller
    three-field fresh-variable erasure query. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticTyping Require GradeInduction HeadFacts.
From ManuscriptArithmeticTerminal Require FreshTest.
From ManuscriptArithmeticTransport Require FreshContradiction.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairDeductions ArithmeticTreeCodes
 ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticAdditionOrder ArithmeticNumeralDeductions
 ArithmeticCallBounds ArithmeticProductComparison ArithmeticMultiplicationLaws ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation fresh:=FreshTest.var0.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation two:=(Succ one).
Local Abbreviation pm:=ArithmeticStructuralCallBounds.pair_monotone.
Local Abbreviation weak:=ArithmeticCallBounds.forget_successor.
Lemma twice G i:derives G(Eq(Add i i)(Mul i two)).
Proof. apply symmetry;eapply ArithmeticEquality.transitivity;[apply arithmetic,multiplication_successor|apply addition_left,ArithmeticMultiplicationLaws.one_right]. Qed.
Lemma twice_below G t i (H:derives G(Le two i)):derives G(Le(Succ(Add i i))(pair_term t i)).
Proof.
 unfold pair_term;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 eapply transitive;[|apply ArithmeticPairDeductions.tag_margin]. apply ArithmeticSuccessorDeductions.successor_monotone.
 eapply left_equality;[apply symmetry,twice|]. apply ArithmeticProductComparison.monotone;[apply ArithmeticDigitBounds.extend_left|
 eapply transitive;[exact H|apply ArithmeticDigitBounds.extend_left]].
Qed.
Lemma tail G c t:derives G(Le(pair_term fresh(pair_term fresh Zero))(tuple_term[c;t;fresh;Zero])).
Proof.
 set (i:=pair_term fresh(pair_term Zero Zero)).
 apply weak,ArithmeticPairDeductions.ordered. eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply transitive with(t:=Succ(Add i i));[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionOrder.monotone|
 apply twice_below].
 - apply weak,ArithmeticPairDeductions.left_bound.
 - apply pm;[apply reflexive|apply zero].
 - eapply transitive;[|apply ArithmeticPairDeductions.tag_bound]. change (derives G(Le(numeral 2)(numeral 32)));apply ArithmeticNumeralDeductions.order;lia.
Qed.
Theorem from_typing G V H c t (D:derives G(GradeInduction.typed V H one HeadFacts.probe_types HeadFacts.probe_grades c t fresh Zero)):
 derives G(Le FreshContradiction.query V).
Proof.
 eapply transitive;[|exact(ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ D))].
 eapply transitive;[|apply weak,ArithmeticPairDeductions.right_bound].
 eapply transitive;[|apply weak,ArithmeticPairDeductions.right_bound].
 apply pm;[eapply transitive;[|apply ArithmeticPairDeductions.tag_bound];apply ArithmeticNumeralDeductions.order;cbn;lia|].
 apply pm;[eapply transitive;[|apply ArithmeticPairDeductions.tag_bound];change (derives G(Le(numeral 1)(numeral 32)));apply ArithmeticNumeralDeductions.order;lia|apply tail].
Qed.
Print Assumptions from_typing.
