(** Dispatch the genuine body child of a lambda or product. Only the current
    full operand, the parent's rows and its actual shift reach the donor. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticSuccessorDeductions ArithmeticLogicalDeductions.
From ManuscriptArithmeticTyping Require Import TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import Frame RawWrites Donor Children Answer AnswerViews.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.

Theorem descend D P (supply:Donor.provider D P) G e root n k u w t a x u' b c y Z
 (env:ambient D P G e root)(arg:operand D G e n k u w)
 (parent:derives G(erases(e 1)(e 2)(Succ n)t a))(whole:derives G(sub(e 3)(e 4)k u t x))
 (link:derives G(shifted(e 3)(e 4)u u'))(body:derives G(erases(e 1)(e 2)(Succ(Succ n))b c))
 (row:derives G(sub(e 3)(e 4)(Succ k)u' b y))(lower:derives G(Le(Succ b)root))
 (use:forall J f v (mv:moves G J f),
 derives J(shifted(rn f(e 14))(rn f(e 15))(rn f w)v)->
 operand D J(Frame.mapped(rn f)e)(Succ(rn f n))(Succ(rn f k))(rn f u')v->
 derives J(result(rn f(e 10))(rn f(e 11))(rn f(e 12))(rn f(e 13))(Succ(rn f n))(Succ(rn f k))v(rn f c)(rn f y))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(d:=supply G e n k u w t a x u' (assumptions env)(cut arg)parent whole(current arg)link).
 eapply(Donor.read _ _ _ _ _ _ _ _ d);intros J f v mv shift live0.
 pose(arg':=replacement D J(Frame.mapped(rn f)e)(Succ(rn f n))(Succ(rn f k))(rn f u')v
  (ArithmeticSuccessorDeductions.successor_monotone _ _ _(mv _ (cut arg)))live0).
 pose proof(mv _ body)as b0;rewrite erases_ren in b0.
 pose proof(mv _ row)as sub0;rewrite sub_ren in sub0.
 apply(use J f v mv shift arg');exact(Children.call _ _ _ _ _ _ _ _ _ _ _ _
  (Children.move _ _ _ _ _ _ _ mv env)arg' b0 sub0(mv _ lower)).
Qed.
Print Assumptions descend.
