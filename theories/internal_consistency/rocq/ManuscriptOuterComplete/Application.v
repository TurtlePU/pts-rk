(** Split the actual pass link only after recurring on both physical
    subcertificates. Both writers consume the two resulting joint answers. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require Import CertificateLabels LabelViews.
From ManuscriptPositiveRouting Require Import HitTyping Settings Recursion Principal.
From ManuscriptPositiveRouting Require PassCases Finish Introductions RoundBudget.
From ManuscriptHitSite Require Physical.
From ManuscriptPricedFire Require Frame.
From ManuscriptOuterWalk Require Rules Schema Answer Children Hit.
From ManuscriptOuterComplete Require Kept.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Definition result (e a:env) x y:=Answer.result e(a 0)(a 1)(a 2)(app_cert a)(ap(a 7)(a 8))x y(a 14)(a 12).
Lemma result_ren e a x y f:rename_formula f(result e a x y)=result(act f e)(act f a)(rn f x)(rn f y).
Proof. unfold result;rewrite Answer.result_ren,cert_ren;unfold ap;rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.

Lemma route G e a h v x y c (M:derives G(models e))(fund:derives G(RoundBudget.funding e))
 (I:derives G(Schema.past e(app_cert a)))
 (parent:derives G(incoming e(a 0)(a 1)(a 2)(app_cert a)(ap(a 7)(a 8))(ap h v)(a 14)(a 12)))
 (op:derives G(incoming e(a 0)(a 1)(a 2)(a 9)(a 7)h(product a)(a 13)))
 (arg:derives G(incoming e(a 0)(a 1)(a 2)(a 10)(a 8)v(a 5)(a 11)))
 (orig:TypingViews.premises G(e 11)(Succ(e 10))(TypingProgram.original elim_app a))
 (row:derives G(pass e(ap(a 7)(a 8))(ap h v)x y c))(pos:derives G(Le(Succ Zero)c)):
 derives G(result e a x y).
Proof.
 eapply(PassCases.application _ _ _ _ _ _ _ _ _ _ M row pos);intros J f m F L U N cf cu flag pf pu linkrow.
 pose(w:=act f e);pose(t:=act f a).
 pose proof(m _ M)as mm;rewrite models_ren in mm.
 pose proof(m _ fund)as ff;rewrite Physical.funds_ren in ff.
 pose proof(m _ I)as ih;rewrite Schema.past_ren,cert_ren in ih.
 pose proof(m _ op)as op';pose proof(m _ arg)as arg';pose proof(m _ parent)as par;rewrite incoming_ren in op',arg',par.
 rewrite product_ren in op';unfold ap in par;rewrite cert_ren,!ArithmeticBinaryConstructors.binary_rename in par.
 pose proof(m _ row)as pr;rewrite pass_ren in pr;unfold ap in pr;rewrite !ArithmeticBinaryConstructors.binary_rename in pr.
 pose(fields:=[t 3;t 4;t 5;t 6;t 7;t 8;t 9;t 10]).
 pose(left_lt:=child_code J CApplication fields 6 ltac:(unfold fields;cbn;lia)).
 pose(right_lt:=child_code J CApplication fields 7 ltac:(unfold fields;cbn;lia)).
 pose(fc:=Schema.child _ w (app_cert t)(t 9) _ _ _ _ _ _ _ _ _ _ mm ih left_lt op' pf).
 pose(uc:=Schema.child _ w (app_cert t)(t 10) _ _ _ _ _ _ _ _ _ _ mm ih right_lt arg' pu).
 pose(tv:=Frame.wires (rn f h)(rn f v)F L U N(rn f x)(rn f y)cf cu(rn f c) Zero Zero Zero Zero Zero).
 rewrite result_ren;eapply(Finish.flags _ w _ _ _ _ _ _ _ _ mm linkrow);intros K push decision.
 - eapply(Kept.from_children K w t tv (push _ mm)(push _ ff) _ (push _ fc)(push _ uc)).
   Unshelve. constructor;[exact(push _ par)|exact(push _ op')|exact(push _ arg')| |exact(push _ pr)|exact(push _ pf)|exact(push _ pu)|exact decision].
   intros idx code ys slot;exact(push _ (Principal.orig_ren _ _ _ _ _ m orig idx code ys slot)).
 - refine(and_left _ _ _(Hit.from_children K w t tv (push _ mm)(push _ ff) _ (push _ fc)(push _ uc))).
   constructor;[exact(push _ par)|exact(push _ op')|exact(push _ arg')| |exact(push _ pr)|exact(push _ pf)|exact(push _ pu)|exact decision].
   intros idx code ys slot;exact(push _ (Principal.orig_ren _ _ _ _ _ m orig idx code ys slot)).
Qed.

Theorem positive:Rules.positive elim_app.
Proof.
 intros G e a h x y c b M fund ih par passrow kids raw pos.
 pose(T:=(and_left _ _ _ par):derives G(Introductions.type e(a 0)(a 1)(a 2)(app_cert a)(ap(a 7)(a 8))(a 14)(a 12))).
 pose(H:=(and_right _ _ _ par):derives G(Introductions.label e(app_cert a)h)).
 pose(F:=kids 0 _ _ eq_refl:derives G(Introductions.type e(a 0)(a 1)(a 2)(a 9)(a 7)(product a)(a 13))).
 pose(U:=kids 1 _ _ eq_refl:derives G(Introductions.type e(a 0)(a 1)(a 2)(a 10)(a 8)(a 5)(a 11))).
 change(derives G(Schema.past e(app_cert a)))in ih.
 change(derives G(pass e(ap(a 7)(a 8))h x y c))in passrow.
 change(derives G(result e a x y)).
 eapply(Principal.marks _ _ _ _ _ _ (old_labels _ _ M) H);intros J f m l v hl hv eqh.
 pose(w:=act f e);pose(t:=act f a);pose proof(m _ passrow)as pp;rewrite pass_ren in pp;unfold ap in pp;rewrite ArithmeticBinaryConstructors.binary_rename in pp.
 pose proof(m _ fund)as bud;rewrite Physical.funds_ren in bud.
 pose proof(m _ M)as mm;rewrite models_ren in mm;pose proof(m _ ih)as lower;rewrite Schema.past_ren,cert_ren in lower.
 pose proof(m _ T)as ty;rewrite Introductions.type_ren,cert_ren in ty;unfold ap in ty;rewrite ArithmeticBinaryConstructors.binary_rename in ty.
 pose proof(m _ F)as fn;rewrite Introductions.type_ren,product_ren in fn;pose proof(m _ U)as arg;rewrite Introductions.type_ren in arg.
 pose proof(m _ H)as mk;unfold Introductions.label,CertificateLabels.row in mk;rewrite fact_rename in mk;cbn [map]in mk;rewrite cert_ren in mk.
 rewrite result_ren;eapply(route J w t l v _ _ _ mm bud lower).
 - apply and_intro;[exact ty|eapply two_equal;[apply eq_reflexivity|apply symmetry;exact eqh|exact mk]].
 - exact(and_intro _ _ _ fn hl).
 - exact(and_intro _ _ _ arg hv).
 - exact(Principal.orig_ren _ _ _ _ _ m raw).
 - eapply Introductions.pass_inputs;[exact pp|apply eq_reflexivity|apply symmetry;exact eqh].
 - exact(m _ pos).
Qed.
Print Assumptions positive.
