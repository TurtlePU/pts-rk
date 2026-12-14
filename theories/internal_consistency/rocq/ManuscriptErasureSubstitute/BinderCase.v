(** Replay a lambda or product erasure on the children of the actual full
    substitution. The single donor call occurs at the full binder link. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallBounds ArithmeticOrderDeductions ArithmeticEquality ArithmeticLogicalDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews TypingViews.
From ManuscriptErasureSubstitute Require Import Frame Geometry Services RawWrites Answer AnswerViews Children Donor BinderView.
From ManuscriptErasureSubstitute Require LambdaJoin ProductPayload Fork.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.

Definition joined G e n k w v p a A B (F:derives G(frame e))(cut:derives G(Le k n))
 (depth:derives G(Le n(e 10)))(ls:derives G(Le A(e 10)))(rs:derives G(Le B(e 10)))
 (sw:derives G(scoped(e 22)(e 23)n w))(sv:derives G(scoped(e 22)(e 23)(Succ n)v))
 (sa:derives G(scoped(e 22)(e 23)(Succ n)(erased_domain p a)))(sb:derives G(scoped(e 22)(e 23)(Succ(Succ n))(erased_body p a)))
 (shift:derives G(shifted(e 14)(e 15)w v))(site:sites G(e 1)(e 4)(Succ(e 3))(e 2)(shape p)a)
 (left:derives G(result(e 10)(e 11)(e 12)(e 13)n k w(erased_domain p a)A))
 (right:derives G(result(e 10)(e 11)(e 12)(e 13)(Succ n)(Succ k)v(erased_body p a)B)):
 derives G(result(e 20)(e 21)(e 12)(e 13)n k w(ErasureFunctionViews.raw(shape p)a)(node p a A B)).
Proof.
 destruct p.
 - apply(ProductPayload.joined G e n k w v a A B);[|exact left|exact right].
   constructor;[exact F|exact cut|exact depth|exact ls|exact rs|exact sw|exact sv|exact sa|exact sb|exact shift|
   exact(snd site 0 _ _ eq_refl)|exact(snd site 1 _ _ eq_refl)|exact(snd site 2 _ _ eq_refl)|exact(snd site 3 _ _ eq_refl)|
   exact(snd site 4 _ _ eq_refl)|exact(snd site 5 _ _ eq_refl)].
 - exact(LambdaJoin.join G e n k w v A B(a 3)(a 4) F depth ls rs sw shift left right).
Qed.
Theorem replay D P (supply:Donor.provider D P) G e d n k u w p a z
 (env:ambient D P G e d)(arg:operand D G e n k u w)(head:derives G(Eq(full(shape p)a)d))
 (dep:derives G(Eq(a 0)(Succ n)))(site:sites G(e 1)(e 4)(Succ(e 3))(e 2)(shape p)a)
 (src:derives G(erases(e 1)(e 2)(Succ n)(full(shape p)a)(ErasureFunctionViews.raw(shape p)a)))
 (whole:derives G(sub(e 3)(e 4)k u(full(shape p)a)z)):
 derives G(result(e 10)(e 11)(e 12)(e 13)n k w(ErasureFunctionViews.raw(shape p)a)z).
Proof.
 eapply(Services.canon _ _ _ _ _ _ _ _ _ _ (funding env)(current arg)(cut arg)src).
 eapply(BinderView.inspect _ p _ _ _ _ _ _ _ (get _ _ source_raw(funding env))whole);intros J f A B q mv result0 link ls rs.
 pose(E:=Children.move _ _ _ _ _ _ _ mv env);pose(arg1:=Children.carry D G J f e n k u w mv arg).
 pose(i:=Frame.mapped(rn f)e);pose(b:=acted f a).
 pose(s:=move_sites _ _ _ _ _ _ _ _ _ mv site).
 pose(proof:=BinderView.kids J(i 1)(i 2)(i 3)(i 4)p b(rn f n)(mv _ dep)s).
 pose(l:=and_left _ _ _ proof);pose(r:=and_right _ _ _ proof).
 pose proof(mv _ head)as h;cbn[rename_formula]in h;rewrite full_ren in h;pose(low:=smaller _ p b _ h).
 pose proof(mv _ whole)as sub0;rewrite sub_ren,full_ren in sub0.
 pose proof(mv _ src)as c;rewrite erases_ren,full_ren,raw_ren in c.
 pose(len:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(within _ _ _ _ _ 0 c))(source_size J i 2(funding E))).
 pose(left_size:=transitive _ _ _ _(within _ _ _ _ _ 3 ls)(raw_size J i 2(funding E))).
 pose(right_size:=transitive _ _ _ _(within _ _ _ _ _ 3 rs)(raw_size J i 2(funding E))).
 rewrite result_ren,raw_ren.
 eapply(AnswerViews.align _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ result0)).
 eapply(Fork.children D P supply J i(rn f d)(rn f n)(rn f k)(rn f u)(rn f w)(full(shape p)b)(ErasureFunctionViews.raw(shape p)b)
 (rn f z)q(domain p b)(body p b)(erased_domain p b)(erased_body p b)A B _ E arg1 c sub0 link l r ls rs
 (and_left _ _ _ low)(and_right _ _ _ low)).
 intros I g v mg shift old left right;rewrite result_ren,raw_ren,node_ren.
 pose(i':=Frame.mapped(rn g)i);pose(b':=acted g b).
 pose(E':=Children.move _ _ _ _ _ _ _ mg E);pose(old':=Children.carry D J I g i (rn f n)(rn f k)(rn f u)(rn f w)mg arg1).
 pose(s':=move_sites _ _ _ _ _ _ _ _ _ mg s).
 pose proof(mg _ l)as lc;pose proof(mg _ r)as rc;rewrite erases_ren in lc,rc.
 rewrite domain_ren,erased_domain_ren in lc;rewrite body_ren,erased_body_ren in rc.
 rewrite erased_domain_ren in left;rewrite erased_body_ren in right.
 exact(joined I i' _ _ _ _ p b' _ _ (funding E')(cut old')(mg _ len)(mg _ left_size)(mg _ right_size)
  (and_left _ _ _(and_right _ _ _(current old')))(and_left _ _ _(and_right _ _ _(current old)))
  (Geometry.body_scope _ _ _ _ _ (funding E')lc)(Geometry.body_scope _ _ _ _ _ (funding E')rc)shift s' left right).
Qed.
Print Assumptions replay.
