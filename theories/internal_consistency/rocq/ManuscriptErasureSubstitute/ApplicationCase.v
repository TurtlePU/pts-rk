From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTreeCodes ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticEquality.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import Services Frame Geometry Children Donor RawWrites Answer AnswerViews ChildrenAnswers.
From ManuscriptErasureSubstitute Require Nodes FullNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Lemma assemble G e n k w l r a b x y (F:derives G(frame e))
 (depth:derives G(Le n(e 10)))(A:derives G(Le a(e 10)))(B:derives G(Le b(e 10)))
 (sl:derives G(sub(e 10)(e 11)k w l x))(cl:derives G(erases(e 12)(e 13)n a x))
 (sr:derives G(sub(e 10)(e 11)k w r y))(cr:derives G(erases(e 12)(e 13)n b y)):
 derives G(result(e 20)(e 21)(e 12)(e 13)n k w(ap l r)(ap a b)).
Proof.
 pose(fee:=larger_price _ _ _ _ (grow G e 2 5 ltac:(lia)F)(get _ _ target_price F)).
 eapply(Nodes.application G (e 20)(e 21)(e 12)(e 13)(e 10)n k w
   (get _ _ target_raw F)(get _ _ target_six F)fee(transitive _ _ _ _ fee(get _ _ target_six_width F))).
 - apply(slots _ _ [k;w;l;r;x;y]);exact(within _ _ _ _ _ 0 sl,(within _ _ _ _ _ 1 sl,
   (within _ _ _ _ _ 2 sl,(within _ _ _ _ _ 2 sr,(within _ _ _ _ _ 3 sl,(within _ _ _ _ _ 3 sr,tt)))))).
 - apply(slots _ _ [n;a;b;x;y]);exact(depth,(A,(B,(within _ _ _ _ _ 3 sl,(within _ _ _ _ _ 3 sr,tt))))).
 - exact(copy G e 2 6 _ _ ltac:(lia)ltac:(lia) F sl).
 - exact(copy G e 2 6 _ _ ltac:(lia)ltac:(lia) F sr).
 - exact cl.
 - exact cr.
Qed.
Theorem children G e n k w aa bb A B (F:derives G(frame e))(depth:derives G(Le n(e 10)))
 (asize:derives G(Le A(e 10)))(bsize:derives G(Le B(e 10)))
 (left:derives G(result(e 10)(e 11)(e 12)(e 13)n k w aa A))
 (right:derives G(result(e 10)(e 11)(e 12)(e 13)n k w bb B)):
 derives G(result(e 20)(e 21)(e 12)(e 13)n k w(ap aa bb)(ap A B)).
Proof.
 eapply(read_two _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left right);intros J f x y mv sl cl sr cr.
 rewrite result_ren;unfold ap;rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ F)as p;rewrite frame_ren in p.
 exact(assemble J(Frame.mapped(rn f)e)_ _ _ _ _ _ _ _ _ p(mv _ depth)(mv _ asize)(mv _ bsize)sl cl sr cr).
Qed.

Theorem apply_case D P G e d n k u w a b aa bb z
 (env:ambient D P G e d)(arg:operand D G e n k u w)
 (top:derives G(Eq(ap a b)d))(src:derives G(erases(e 1)(e 2)(Succ n)(ap a b)(ap aa bb)))
 (left:derives G(erases(e 1)(e 2)(Succ n)a aa))(right:derives G(erases(e 1)(e 2)(Succ n)b bb))
 (whole:derives G(sub(e 3)(e 4)k u(ap a b)z)):
 derives G(result(e 10)(e 11)(e 12)(e 13)n k w(ap aa bb)z).
Proof.
 eapply(Services.canon _ _ _ _ _ _ _ _ _ _ (funding env)(current arg)(cut arg)src).
 eapply(FullNodes.application _ _ _ _ _ _ _ _ _ (get _ _ source_raw(funding env))whole);intros J f x y mv shape l r.
 pose(E:=Children.move _ _ _ _ _ _ _ mv env);pose(o:=Children.carry D G J f e n k u w mv arg).
 pose(i:=Frame.mapped(rn f)e).
 pose proof(mv _ top)as head;cbn[rename_formula]in head;unfold ap in head;rewrite ArithmeticBinaryConstructors.binary_rename in head.
 pose proof(mv _ left)as a1;pose proof(mv _ right)as b1;rewrite erases_ren in a1,b1.
 pose(l0:=Children.call _ _ _ _ _ _ _ _ _ _ _ _ E o a1 l (right_equality _ _ _ _ head(ArithmeticBinaryConstructors.first_bound _ _ _ _))).
 pose(r0:=Children.call _ _ _ _ _ _ _ _ _ _ _ _ E o b1 r (right_equality _ _ _ _ head(ArithmeticBinaryConstructors.second_bound _ _ _ _))).
 rewrite result_ren;unfold ap;rewrite ArithmeticBinaryConstructors.binary_rename.
 eapply(AnswerViews.align _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(ArithmeticEquality.symmetry _ _ _ shape)).
 eapply(children J i _ _ _ _ _ _ _ (funding E));[| | |exact l0|exact r0].
 - eapply transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _(within _ _ _ _ _ 0 a1))|exact(source_size J i 2(funding E))].
 - exact(transitive _ _ _ _(within _ _ _ _ _ 3 l)(raw_size J i 2(funding E))).
 - exact(transitive _ _ _ _(within _ _ _ _ _ 3 r)(raw_size J i 2(funding E))).
Qed.
Print Assumptions apply_case.
