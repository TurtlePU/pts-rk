(** Install the processed lambda in the input registers of the actual
    product comparison. All temporary checkers can be allocated there. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping Settings.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptPositiveDescent Require HeadGrade TypedCap.
From ManuscriptHitGeneration Require Principal.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptHitPricedStart Require Endpoint.
From ManuscriptPricedGeneration Require Generation State.
From ManuscriptHitCommon Require Receiver.
From ManuscriptPricedReturn Require AtApplication Head.
From ManuscriptPricedFire Require Frame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Definition view A b ca cb hb:env:=fields[A;b;ca;cb;hb](fun _=>Zero).
Definition source(e a d:env):env:=fields[e 6;e 7;e 2;e 3;e 8;e 9;a 0;a 1;a 2;a 13;
 d 0;d 1;d 2;d 3;d 4](fun _=>Zero).
Definition call(a t:env):=Principal.data(t 4)(t 5)(t 6)(t 7)(a 3)(a 4)(a 5)(a 6)(a 11)(a 12)(t 11)(t 12)(t 2)(t 3).
Definition width(e a:env):=State.width(source e a(fun _=>Zero))(AtApplication.pool e a).
Lemma width_ren e a f:rn f(width e a)=width(act f e)(act f a).
Proof. unfold width;rewrite State.width_ren;reflexivity. Qed.
Record exposed G(t d:env):Type:={
 full:derives G(Eq(t 2)(TypingProgram.lam(d 0)(d 1)));
 marks:derives G(Eq(t 3)(TypingProgram.lam(SubjectTags.grades(d 2)(d 3))(d 4)))
}.
Arguments full {_ _ _}. Arguments marks {_ _ _}.
Lemma move G J f t d (m:TypingViews.moves G J f)(v:exposed G t d):exposed J(act f t)(act f d).
Proof. destruct v as [s l];constructor.
 - pose proof(m _ s)as p;cbn [rename_formula]in p;unfold TypingProgram.lam in p;rewrite ArithmeticBinaryConstructors.binary_rename in p;exact p.
 - pose proof(m _ l)as p;cbn [rename_formula]in p;unfold TypingProgram.lam,SubjectTags.grades in p;
   rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in p;exact p.
Qed.
Theorem open_site G e a t Z (s:Frame.input G e a t)
 (use:forall J f,TypingViews.moves G J f->forall d,exposed J(act f t)d->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Head.open_hit G(e 18)(e 19)(e 16)(e 17)(Succ(e 4))(t 2)(t 3)(t 4)(t 5)(t 6)(t 7)Z
  (Settings.phy_pass _ _ (Frame.models s))(HitTyping.fired _ _ _ _ _ _ _ _ _ _ _ _ _ _(Frame.fired s))).
 intros J f m A b ca cb hb fn lab c l;apply(use J f m(view A b ca cb hb));constructor;assumption.
Qed.
Definition rows e a t d U H K h v:=
 let p:=fields(ManuscriptPricedGeneration.Result.args(source e a d)(call a t)U H K h(State.bill h))(fun _=>Zero) in
 ManuscriptPricedGeneration.Result.rows p v.
Lemma received G e a t d W P H K (s:Frame.input G e a t)(head:exposed G t d)
 (dst:Receiver.worlds G W P H K)(room:derives G(Le(width e a)W)):
 derives G(ManuscriptPricedGeneration.Result.result(source e a d)(call a t)W H K(AtApplication.pool e a)(State.bill(AtApplication.pool e a))).
Proof.
 pose(M:=Frame.models s);pose(site:=Frame.fired s);
 pose(orig:=HitTyping.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ site);pose(price:=Frame.prices _ _ _ _ s).
 eapply Generation.from_models.
 - exact(Settings.raw _ _ M).
 - exact(and_intro _ _ _ (Settings.dest_typing _ _ M)(Settings.dest_labels _ _ M)).
 - exact(TypedCap.wires _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Frame.operator s)(full head)(marks head)).
 - exact(Frame.operand s).
 - exact(Settings.original _ _ M _ _(orig 0 _ _ eq_refl)).
 - exact(Settings.original _ _ M _ _(orig 1 _ _ eq_refl)).
 - exact(Endpoint.member _ _ (Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)) 20 _ eq_refl price).
 - exact(Endpoint.member _ _ (Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)) 21 _ eq_refl price).
 - exact(Endpoint.member _ _ (Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)) 16 _ eq_refl price).
 - exact dst.
 - exact room.
Qed.
Print Assumptions received.
