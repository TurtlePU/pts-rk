From Stdlib Require Import List.
From ManuscriptPositiveRouting Require Import HitTyping Settings Recursion Principal PassCases Finish FrameCaps.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticFormulaActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma route G funding(get:service funding)e root a h v z x y c
 (A:derives G(subst_formula e funding))(M:derives G(models e))(I:derives G(past(both 11 schema)e root))
 (f_lt:derives G(Le(Succ(a 9))root))(u_lt:derives G(Le(Succ(a 10))root))
 (parent:derives G(incoming e(a 0)(a 1)(a 2)(app_cert a)(ap(a 7)(a 8))(ap h v)(a 14)(a 12)))
 (op:derives G(incoming e(a 0)(a 1)(a 2)(a 9)(a 7)h(product a)(a 13)))
 (arg:derives G(incoming e(a 0)(a 1)(a 2)(a 10)(a 8)v(a 5)(a 11)))
 (orig:TypingViews.premises G(e 11)(Succ(e 10))(TypingProgram.original elim_app a))
 (row:derives G(pass e(ap(a 7)(a 8))(ap h v)x y c))
 (C:derives G(cap e(ap(a 7)(a 8))(ap h v)z(Succ(e 4))))(Z:derives G(range e z))(pos:derives G(Le(Succ Zero)c)):
 derives G(cap e x y z(e 4)).
Proof.
 eapply(PassCases.application _ _ _ _ _ _ _ _ _ _ M row pos);intros J f m F L U N cf cu flag pf pu linkrow.
 pose(w:=act f e);pose(t:=act f a).
 pose proof(m _ M)as mm;rewrite models_ren in mm;pose proof(m _ Z)as zz;rewrite range_ren in zz.
 pose proof(m _ I)as ih;rewrite past_ren in ih.
 pose proof(m _ C)as cc;rewrite Recursion.cap_ren in cc;unfold ap in cc;rewrite !ArithmeticBinaryConstructors.binary_rename in cc.
 pose proof(m _ op)as op';pose proof(m _ arg)as arg';pose proof(m _ parent)as par;rewrite incoming_ren in op',arg',par.
 rewrite product_ren in op';unfold ap in par;rewrite cert_ren,!ArithmeticBinaryConstructors.binary_rename in par.
 pose proof(m _ row)as pr;rewrite pass_ren in pr;unfold ap in pr;rewrite !ArithmeticBinaryConstructors.binary_rename in pr.
 pose(S:=next_range _ _ _ zz);pose(old:=FrameCaps.previous _ _ _ _ _ _ (Settings.ready _ _ mm)(and_right _ _ _ S)).
 pose(kids:=FrameCaps.children _ _ _ _ _ _ _ _ _ _ _ old (Settings.field _ _ _ _ 1 mm pu)(Settings.field _ _ _ _ 2 mm pu)cc).
 pose(fc:=Recursion.child _ w _ _ _ _ _ _ _ _ _ _ _ _ _ mm ih(m _ f_lt)op' pf(and_left _ _ _ kids)S).
 pose(uc:=Recursion.child _ w _ _ _ _ _ _ _ _ _ _ _ _ _ mm ih(m _ u_lt)arg' pu(and_right _ _ _ kids)(raw_range _ _ _ zz)).
 rewrite Recursion.cap_ren;eapply(Finish.flags _ w _ _ _ _ _ _ _ _ mm linkrow);intros K push decision.
 - exact(Finish.kept _ w _ _ _ _ _ _ _ (push _ mm)(push _ zz)(push _ fc)(push _ uc) decision).
 - pose proof(m _ A)as budget;rewrite ArithmeticFormulaActions.rename_subst_formula in budget.
   eapply(Finish.hit _ funding get w t (rn f h)(rn f v) F L U N (rn f x)(rn f y)cf cu(rn f c)(rn f z));
   [exact(push _ budget)|exact(push _ mm)|exact(push _ zz)| |exact(push _ fc)|exact(push _ uc)].
   constructor;[exact(push _ par)|exact(push _ op')|exact(push _ arg')| |exact(push _ pr)|exact(push _ pf)|exact(push _ pu)|exact decision].
   intros idx code ys slot;exact(push _ (Principal.orig_ren _ _ _ _ _ m orig idx code ys slot)).
Qed.
Print Assumptions route.
