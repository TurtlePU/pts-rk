(** Produce the shift of the hidden classifier of any actual six-rule
    certificate. The existing shift budget covers the original scope calls. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCallEnvelope ArithmeticExponentLaws.
From ManuscriptArithmeticTyping Require Import TypingViews GradeInduction.
From ManuscriptErasureShift Require Import Resources.
From ManuscriptSignedShift Require ScopedShift.
From ManuscriptOperandScope Require Source Nodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma sufficient G a(F:derives G(funded a)):derives G(Nodes.ready a).
Proof.
 apply and_intro;[exact F|];eapply transitive;[|exact(shift_room _ _(base _ _ F))].
 pose(B:=a 4);pose(e:=ArithmeticShiftEnvelopes.exponent B B).
 eapply transitive;[exact(ArithmeticCallEnvelope.call_bound G e ArithmeticCheckerProgram.Scope [B;B]
 (ArithmeticShiftEnvelopes.small G B B) ltac:(repeat split;first[apply ArithmeticShiftEnvelopes.field_envelope,reflexive|exact tt]))|].
 apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.next_increases.
Qed.
Theorem scope G a n D E c u T g (F:derives G(funded a))(P:derives G(typed(a 0)(a 1)n D E c u T g)):
 derives G(And(ShiftFrame.scope(a 4)(a 5)n u)(ShiftFrame.scope(a 4)(a 5)n T)).
Proof. exact(Source.from_typing _ a _ _ _ _ _ _ _ (sufficient _ _ F)P). Qed.
Theorem shifted G a n D E c u T g k Z (F:derives G(funded a))(cut:derives G(Le k n))
 (P:derives G(typed(a 0)(a 1)n D E c u T g))
 (use:forall J f,TypingViews.moves G J f->forall T',
 derives J(graph(rename_term f(a 6))(rename_term f(a 7))(rename_term f k)(rename_term f T)T')->
 derives J(ShiftFrame.scope(rename_term f(a 6))(rename_term f(a 7))(Succ(rename_term f n))T')->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply ScopedShift.shifted;[exact(base _ _ F)|exact cut|exact(and_right _ _ _(scope _ _ _ _ _ _ _ _ _ F P))|exact use]. Qed.
Print Assumptions scope.
Print Assumptions shifted.
