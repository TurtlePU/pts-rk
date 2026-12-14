(** One tight predecessor for both recursive calls of dependent elimination. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTypedSourceApplicationRules
 ArithmeticShiftPolynomial ArithmeticAdditionOrder.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassCertificateCost Require Double Physical Nested.
From ManuscriptOperandWeakening Require Install.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Child ApplicationChildren ApplicationData.
From ManuscriptRetainedPrice Require Shell.
From ManuscriptRetainedEntry Require View Credit.
From ManuscriptRetainedBudget Require Budget.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptApplicationPrice Require Clocks Product.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation app:=(Rules.coords elim_app).
Definition reserve:=Clocks.reserve.
Definition extra:=Clocks.extra.
Definition start:=Clocks.start.
Definition shell_room:=Clocks.shell_room.
Definition bounded_extra:=Clocks.bounded_extra.
Definition extra_ren:=Clocks.extra_ren.
Definition extra_sub:=Clocks.extra_sub.

Theorem peel G a h Z (old:le G(app a 0)(Q h))
 (use:forall J f,moves G J f->forall j,derives J(Eq(rn f h)(Succ j))->
  le J(rn f(a 9))(Q j)->le J(rn f(a 10))(Q j)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Nested.peel G h(atom CApplication)(codes(oldfn a))Z old).
 intros J f m j pred _ tail;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in tail.
 pose(slots:=fun i x (occ:nth_error(oldfn(act f a))i=Some x)=>
   transitive _ _ _ _ (Physical.field_le J _ i x occ)(transitive _ _ _ _ (Physical.mass_le _ _)tail)).
 exact(use J f m j pred(slots 6 _ eq_refl)(slots 7 _ eq_refl)).
Qed.
Lemma same G fn a w t r d h j (strong:derives G(extra w r d h))(pred:derives G(Eq h(Succ j))):
 derives G(extra(state fn a w t)r d j).
Proof. exact(and_intro _ _ _ (and_left _ _ _ strong)(transitive _ _ _ _ (Clocks.after_application _ _ _ _ pred)(and_right _ _ _ strong))). Qed.

Theorem children G p a w t r d h j
 (raw:derives G(model(p 12)(p 13)(Succ(p 12))))(site:derives G(details p a w t))
 (pr:Step.prices G p(app a)w d h)(strong:derives G(extra w r d h))(pred:derives G(Eq h(Succ j)))
 (fn:bool):Step.prices G p(child fn a)(state fn a w t)d j.
Proof.
 pose(out:=Product.from_details _ _ _ _ _ _ _ _ _ raw site pr strong pred).
 pose(old:=Product.slots _ _ _ _(Step.original pr)pred).
 pose(bill:=transitive _ _ _ _ (Double.bump 21 G (Budget.height d j))(shell_room _ _ _ _ pred)).
 constructor.
 - destruct fn.
   + exact(and_intro _ _ _ (Product.full out true)(and_intro _ _ _ (Product.marks out true)(Product.product out))).
   + exact(and_intro _ _ _ (Product.full out false)(and_intro _ _ _ (Product.marks out false)(Product.domain out))).
 - exact(Step.operand pr).
 - destruct fn;[exact(old 6 _ eq_refl)|exact(old 7 _ eq_refl)].
 - exact(transitive _ _ _ _ bill(Step.workspace pr)).
 - exact(transitive _ _ _ _ bill(Step.write_room pr)).
Qed.
Theorem children_at G p a w t r d h j
 (raw:derives G(model(p 12)(p 13)(Succ(p 12))))(site:derives G(details p a w t))
 (pr:Step.prices G p(app a)w d h)(strong:derives G(extra w r d h))(pred:derives G(Eq h(Succ j))) fn big_d big_h:
 Step.prices G p(child fn a)(Child.priced(state fn a w t)big_d big_h)d j.
Proof.
 destruct(children G p a w t r d h j raw site pr strong pred fn)as [s u k room fee].
 exact(Step.Prices G p(child fn a)(Child.priced(state fn a w t)big_d big_h)d j s u k room fee).
Qed.
Theorem fields G p a w t r d h j
 (raw:derives G(model(p 12)(p 13)(Succ(p 12))))(site:derives G(details p a w t))
 (pr:Step.prices G p(app a)w d h)(strong:derives G(extra w r d h))(pred:derives G(Eq h(Succ j))):
 Install.fit G(Q d)(Product.wires a t).
Proof. exact(Product.fields(Product.from_details G p a w t r d h j raw site pr strong pred)). Qed.
Theorem at_height G p a w t r d h j
 (raw:derives G(model(p 12)(p 13)(Succ(p 12))))(site:derives G(details p a w t))
 (pr:Step.prices G p(app a)w d h)(strong:derives G(extra w r d h))(pred:derives G(Eq h(Succ j))):
 Install.fit G(Q(Budget.height d j))(Product.wires a t).
Proof. intros x occ;exact(transitive _ _ _ _ (fields G p a w t r d h j raw site pr strong pred x occ)
 (Double.mono _ _ _(Budget.allowance G d j))). Qed.

Theorem lambda G p a w t r d h j i (site:View.data G p a w t)
 (strong:derives G(extra w r d h))(pred:derives G(Eq h(Succ j))):
 derives G(extra(Credit.state a w t i)(Succ r)(Succ d)j).
Proof.
 pose(fixed:=fst(fst(fst(fst(View.parent site))))).
 pose(raw:=model_at(raw_banks _ p fixed)10 ltac:(cbn;tauto)).
 pose(lift:=and_left _ _ _(View.physical(View.observed site))).
 pose(cost:=Nested.square _ _ _ _ (and_left _ _ _ strong)(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ raw lift)).
 apply and_intro;[exact cost|].
 eapply transitive;[apply Clocks.after_lambda;exact pred|apply successor_right;exact(and_right _ _ _ strong)].
Qed.
Print Assumptions peel.
Print Assumptions children_at.
Print Assumptions at_height.
Print Assumptions lambda.
