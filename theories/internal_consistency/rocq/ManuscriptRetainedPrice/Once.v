(** The child selector uses D=d+1+8h and F=D+8h. Read its actual trace
    to charge the retained abstraction to d+16h+18, at any raw or trace
    table width. The three parent wires can be priced from the cuts in
    the reachable request itself. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionOrder ArithmeticPairSquaring
 ArithmeticAdditionAssociativity ArithmeticMultiplicationLaws ArithmeticNumeralDeductions ArithmeticSuccessorDeductions
 ArithmeticCallBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassCertificateCost Require Double Nested Rewrite.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPricedCuts Require Cut.
From ManuscriptDeletionWalk Require Invariant Services Rules Abstraction.
From ManuscriptRetainedPrice Require Shell Transfer.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition cut_height:=Double.score.
Definition lifted_height d h:=Double.score(Succ d)h.
Definition selected_height d h:=Double.score(lifted_height d h)h.
Definition height d h:=Shell.height(selected_height d h).
Lemma cut_room G d h:le G(cut_height d h)(selected_height d h).
Proof. eapply transitive;[|apply Double.operand]. apply ArithmeticAdditionOrder.left_monotone,successor_right,reflexive. Qed.
Lemma amount G d h:derives G(Eq(height d h)(Storage.steps 18(Add d(Mul(numeral 16)h)))).
Proof.
 unfold height,Shell.height;do 17 apply successor.
 unfold selected_height,lifted_height,Double.score.
 eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 eapply transitivity;[apply addition_right,symmetry,ArithmeticMultiplicationLaws.distribute_left|].
 eapply transitivity;[apply addition_right,multiplication_left;exact(ArithmeticNumeralDeductions.add 8 8 G)|].
 apply ArithmeticSuccessorDeductions.left_successor.
Qed.
Theorem rebuild G a w t q d h (shape:derives G(Abstraction.shapes a w t))
 (wires:derives G(Shell.child_caps w(Q(cut_height d h))(Q(cut_height d h))(Q(cut_height d h))))
 (selected:le G q(Q(selected_height d h))):le G(Shell.key a t q)(Q(height d h)).
Proof. exact(Shell.from_caps G a w t q _ _ _ shape wires selected(cut_room G d h)(reflexive _ _)). Qed.
Theorem from_trace G a w t q d h X S B
 (shape:derives G(Abstraction.shapes a w t))
 (wires:derives G(Shell.child_caps w(Q(cut_height d h))(Q(cut_height d h))(Q(cut_height d h))))
 (source:le G(Transfer.old_key a)(Q h))(operand:le G(w 9)(Q d))(lift:le G(t 8)(ArithmeticPairSquaring.square(w 9)))
 (table:derives G(Rewrite.table X S))(trace:derives G(Rewrite.row X S B(t 8)(a 8)q))(payload:le G B(Q(lifted_height d h))):
 le G(Shell.key a t q)(Q(height d h)).
Proof.
 pose(child:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(Transfer.strict G a))source).
 pose(raised:=Nested.square _ _ _ _ operand lift).
 pose(paid:=transitive _ _ _ _ raised(Double.mono _ _ _(Double.operand G(Succ d)h))).
 exact(rebuild G a w t q d h shape wires(Nested.accepted _ _ _ _ _ _ _ _ _ table trace payload paid child)).
Qed.
Definition originals(x w:env) h:=And(Le(x 4)(Q h))(And(Le(w 10)(Q h))(Le(x 5)(Q h))).
Lemma cuts G p x w d h (raw:derives G(model(p 12)(p 13)(Succ(p 12))))(req:derives G(Invariant.request p x w))
 (active:derives G(Transfer.active w d d d))(old:derives G(originals x w h)):
 derives G(Shell.child_caps w(Q(cut_height d h))(Q(cut_height d h))(Q(cut_height d h))).
Proof.
 pose(links:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ req)))))).
 pose(body:=and_left _ _ _ links);pose(rest:=and_right _ _ _ links).
 pose(input:=and_right _ _ _ active);pose(last:=and_right _ _ _ old).
 apply and_intro;[exact(Cut.accepted _ _ _ _ _ _ _ _ _ raw body(and_left _ _ _ input)(and_left _ _ _ old))|].
 apply and_intro;[exact(Cut.accepted _ _ _ _ _ _ _ _ _ raw(and_left _ _ _ rest)(and_right _ _ _ input)(and_left _ _ _ last))|
 exact(Cut.accepted _ _ _ _ _ _ _ _ _ raw(and_right _ _ _ rest)(and_left _ _ _ input)(and_right _ _ _ last))].
Qed.
Theorem from_request G p a w t q d h X S B
 (raw:derives G(model(p 12)(p 13)(Succ(p 12))))(req:derives G(Invariant.request p(Rules.coords TypingProgram.intro_lam a)w))
 (shape:derives G(Abstraction.shapes a w t))(old:derives G(originals(Rules.coords TypingProgram.intro_lam a)w h))
 (source:le G(Transfer.old_key a)(Q h))(active:derives G(Transfer.active w d d d))
 (lift:le G(t 8)(ArithmeticPairSquaring.square(w 9)))
 (table:derives G(Rewrite.table X S))(trace:derives G(Rewrite.row X S B(t 8)(a 8)q))(payload:le G B(Q(lifted_height d h))):
 le G(Shell.key a t q)(Q(Storage.steps 18(Add d(Mul(numeral 16)h)))).
Proof.
 eapply right_equality;[unfold Double.ceiling;do 2 apply exponential;apply amount|].
 exact(from_trace G a w t q d h X S B shape(cuts _ _ _ _ _ _ raw req active old)source(and_left _ _ _ active)lift table trace payload).
Qed.
Print Assumptions amount.
Print Assumptions rebuild.
Print Assumptions from_trace.
Print Assumptions from_request.
