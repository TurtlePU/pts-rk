(** Obtain both recursive answers of a binder, with the erased shift which
    connects their replacements. The left child stays in the original depth. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptErasureSubstitute Require Import Frame Children Donor Answer RawWrites BinderChild.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.

Theorem children D P (supply:Donor.provider D P) G e root n k u w t a z u' A B aa bb l r Z
 (env:ambient D P G e root)(arg:operand D G e n k u w)
 (parent:derives G(erases(e 1)(e 2)(Succ n)t a))(whole:derives G(sub(e 3)(e 4)k u t z))
 (link:derives G(shifted(e 3)(e 4)u u'))(left:derives G(erases(e 1)(e 2)(Succ n)A aa))
 (right:derives G(erases(e 1)(e 2)(Succ(Succ n))B bb))
 (sl:derives G(sub(e 3)(e 4)k u A l))(sr:derives G(sub(e 3)(e 4)(Succ k)u' B r))
 (below_l:derives G(Le(Succ A)root))(below_r:derives G(Le(Succ B)root))
 (use:forall J f v,moves G J f->derives J(shifted(rn f(e 14))(rn f(e 15))(rn f w)v)->
 operand D J(Frame.mapped(rn f)e)(Succ(rn f n))(Succ(rn f k))(rn f u')v->
 derives J(result(rn f(e 10))(rn f(e 11))(rn f(e 12))(rn f(e 13))(rn f n)(rn f k)(rn f w)(rn f aa)(rn f l))->
 derives J(result(rn f(e 10))(rn f(e 11))(rn f(e 12))(rn f(e 13))(Succ(rn f n))(Succ(rn f k))v(rn f bb)(rn f r))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(p:=Children.call _ _ _ _ _ _ _ _ _ _ _ _ env arg left sl below_l).
 eapply(BinderChild.descend D P supply G e root n k u w t a z u' B bb r Z env arg parent whole link right sr below_r).
 intros J f v mv shift o q;pose proof(mv _ p)as h;rewrite result_ren in h;exact(use J f v mv shift o h q).
Qed.
Print Assumptions children.
