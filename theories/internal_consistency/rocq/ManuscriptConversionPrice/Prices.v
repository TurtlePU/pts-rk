(** A literal conversion spends one tight predecessor on its typing child
    and on its independent signed witness. Both are physical source slots. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTypedSourceApplicationRules
 ArithmeticAdditionOrder ArithmeticMultiplicationOrder.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassCertificateCost Require Double Nested Physical Renewal.
From ManuscriptPricedJoin Require Key.
From ManuscriptPricedLift Require Profile.
From ManuscriptPricedCuts Require Cut.
From ManuscriptPricedErasure Require Price.
From ManuscriptDeletionWalk Require Import Invariant Rules Child.
From ManuscriptDeletionConversion Require Assemble.
From ManuscriptRetainedBudget Require Budget.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptApplicationPrice Require Clocks.
From ManuscriptConversionPrice Require Reserve.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation head:=(Rules.coords TypingProgram.conversion).
Local Abbreviation erase:=ManuscriptPricedErasure.Price.height.
Definition physical(a:env):=[a 3;a 4;a 5;a 6].
Definition key C T q e:=node CConversion[C;T;q;e].
Lemma slots G a h j (old:le G(head a 0)(Q h))(pred:derives G(Eq h(Succ j))):
 forall i x,nth_error(physical a)i=Some x->le G x(Q j).
Proof.
 assert(top:le G(node CConversion(physical a))(Q(Succ j))).
 { eapply right_equality;[do 2 apply exponential;exact pred|exact old]. }
 pose(tail:=Double.pair_child _ _ _ _ false top).
 intros i x at_i;exact(transitive _ _ _ _ (Physical.field_le G _ i x at_i)(transitive _ _ _ _ (Physical.mass_le _ _)tail)).
Qed.
Theorem peel G a h Z (old:le G(head a 0)(Q h))
 (use:forall J f,moves G J f->forall j,derives J(Eq(rn f h)(Succ j))->
  le J(rn f(a 5))(Q j)->le J(rn f(a 6))(Q j)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Nested.peel G h(atom CConversion)(codes(physical a))Z old).
 intros J f m j pred _ tail;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in tail.
 pose(field:=fun i x (occ:nth_error(physical(act f a))i=Some x)=>
   transitive _ _ _ _ (Physical.field_le J _ i x occ)(transitive _ _ _ _ (Physical.mass_le _ _)tail)).
 exact(use J f m j pred(field 2 _ eq_refl)(field 3 _ eq_refl)).
Qed.
Lemma hidden G p a w C r d h j
 (raw:derives G(model(p 12)(p 13)(Succ(p 12))))(sub:derives G(cut p w(w 5)(a 3)C))
 (pr:Step.prices G p(head a)w d h)(strong:derives G(Reserve.extra w r d h))(pred:derives G(Eq h(Succ j))):
 le G C(Q d).
Proof.
 pose(body:=slots _ _ _ _(Step.original pr)pred 0 _ eq_refl).
 pose(value:=Cut.accepted _ _ _ _ _ _ _ _ _ raw sub(and_left _ _ _ strong)body).
 eapply transitive;[exact value|apply Double.mono].
 eapply transitive;[|exact(and_right _ _ _ (Reserve.application _ _ _ _ _ strong))].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone.
 exact(transitive _ _ _ _ (Reserve.predecessor _ _ _ pred)(Physical.steps_grow 17 _ _)).
Qed.
Theorem child_at G p a w C r d h j
 (raw:derives G(model(p 12)(p 13)(Succ(p 12))))(sub:derives G(cut p w(w 5)(a 3)C))
 (pr:Step.prices G p(head a)w d h)(strong:derives G(Reserve.extra w r d h))(pred:derives G(Eq h(Succ j)))big_d big_h:
 Step.prices G p(Assemble.child a)(Child.priced(Assemble.args w C)big_d big_h)d j.
Proof.
 pose(caps:=Step.caps pr);pose(cls:=hidden _ _ _ _ _ _ _ _ _ raw sub pr strong pred).
 pose(pay:=transitive _ _ _ _ (Double.bump 21 G (ManuscriptRetainedBudget.Budget.height d j))(Clocks.shell_room _ _ _ _ pred)).
 constructor.
 - exact(and_intro _ _ _ (and_left _ _ _ caps)(and_intro _ _ _ (and_left _ _ _(and_right _ _ _ caps))cls)).
 - exact(Step.operand pr).
 - exact(slots _ _ _ _(Step.original pr)pred 2 _ eq_refl).
 - exact(transitive _ _ _ _ pay(Step.workspace pr)).
 - exact(transitive _ _ _ _ pay(Step.write_room pr)).
Qed.
Local Definition syntax:=Key.unary_key CConversion
 (fold_right Key.pair (Key.symbol GEmpty)(map Key.field [0;1;2;3])).
Lemma exact_fee:Key.fee syntax=13. Proof. reflexivity. Qed.
Theorem rebuild G p a w C q e r d h j
 (raw:derives G(model(p 12)(p 13)(Succ(p 12))))(sub:derives G(cut p w(w 5)(a 3)C))
 (pr:Step.prices G p(head a)w d h)(strong:derives G(Reserve.extra w r d h))(pred:derives G(Eq h(Succ j)))
 (chosen:le G q(Q(ManuscriptRetainedBudget.Budget.height d j)))(signed:le G e(Profile.limit(erase r)j)):
 le G(key C(w 13)q e)(Q(ManuscriptRetainedBudget.Budget.height d h)).
Proof.
 pose(z:=ManuscriptRetainedBudget.Budget.height d j);pose(up:=Double.mono G _ _(Budget.allowance G d j)).
 pose(cls:=transitive _ _ _ _ (hidden _ _ _ _ _ _ _ _ _ raw sub pr strong pred)up).
 pose(target:=transitive _ _ _ _ (and_right _ _ _(and_right _ _ _(Step.caps pr)))up).
 pose(eqk:=transitive _ _ _ _ signed(transitive _ _ _ _(Reserve.signed _ _ _ _ _ _ strong pred)up)).
 pose(v:=RoundLogic.fields[C;w 13;q;e](fun _=>Zero)).
 assert(written:le G(key C(w 13)q e)(Q(Storage.steps 13 z))).
 { apply(Key.paid syntax G v z);intros [|[|[|[|i]]]];first[assumption|apply zero]. }
 exact(transitive _ _ _ _ written(transitive _ _ _ _ (Double.mono _ _ _(Renewal.step_count G 13 21 z ltac:(lia)))
  (Clocks.shell_room _ _ _ _ pred))).
Qed.
Print Assumptions peel.
Print Assumptions child_at.
Print Assumptions rebuild.
