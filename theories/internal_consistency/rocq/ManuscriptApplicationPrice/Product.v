(** Reassemble the operator classifier from the four actual slots of
    CApplication and price its genuine substitution in the raw checker. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassCertificateCost Require Double Physical Nested.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptPricedJoin Require Key.
From ManuscriptPricedCuts Require Cut.
From ManuscriptDeletionWalk Require Import Rules ApplicationChildren ApplicationData.
From ManuscriptRetainedPrice Require Shell.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptApplicationPrice Require Clocks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation app:= (Rules.coords elim_app).
Definition slot_prices G a j:=forall i x,nth_error(oldfn a)i=Some x->le G x(Q j).
Lemma slots G a h j (old:le G(app a 0)(Q h))(pred:derives G(Eq h(Succ j))):slot_prices G a j.
Proof.
 assert(top:le G(node CApplication(oldfn a))(Q(Succ j))).
 { eapply right_equality;[do 2 apply exponential;exact pred|exact old]. }
 pose(tail:=Double.pair_child _ _ _ _ false top).
 intros i x at_i;exact(transitive _ _ _ _ (Physical.field_le G _ i x at_i)(transitive _ _ _ _ (Physical.mass_le _ _)tail)).
Qed.
Definition syntax:=Key.binary_key TPi
 (Key.binary_key TApp(Key.binary_key TApp(Key.unary_key TSort(Key.field 0))(Key.unary_key TSort(Key.field 1)))(Key.field 2))(Key.field 3).
Lemma fee:Key.fee syntax=17. Proof. reflexivity. Qed.
Lemma original G a j (inputs:slot_prices G a j):le G(classifier a(a 5)(a 6))(Q(Storage.steps 17 j)).
Proof.
 pose(v:=RoundLogic.fields[a 3;a 4;a 5;a 6](fun _=>Zero)).
 apply(Key.paid syntax G v j);intros [|[|[|[|i]]]];
 first[exact(inputs 0 _ eq_refl)|exact(inputs 1 _ eq_refl)|exact(inputs 2 _ eq_refl)|exact(inputs 3 _ eq_refl)|apply zero].
Qed.
Definition wires(a t:env):=[a 3;a 4;t 6;t 7;t 0;t 1].
Record exposed G (a t:env)d:Type:=Exposed {
 product:le G(classifier a(t 6)(t 7))(Q d);
 domain:le G(t 6)(Q d);
 full:forall fn:bool,le G(if fn then t 0 else t 1)(Q d);
 marks:forall fn:bool,le G(if fn then t 4 else t 5)(Q d);
 fields:Install.fit G(Q d)(wires a t)
}.
Arguments product {_ _ _ _}. Arguments domain {_ _ _ _}. Arguments full {_ _ _ _}.
Arguments marks {_ _ _ _}. Arguments fields {_ _ _ _}.
Lemma from_details G p a w t r d h j
 (raw:derives G(model(p 12)(p 13)(Succ(p 12))))(site:derives G(details p a w t))
 (pr:Step.prices G p(app a)w d h)(strong:derives G(Clocks.extra w r d h))(pred:derives G(Eq h(Succ j))):exposed G a t d.
Proof.
 pose(hidden:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ site)))).
 pose(cut0:=and_left _ _ _ hidden).
 pose(b:=original _ _ _ (slots _ _ _ _(Step.original pr)pred)).
 pose(price:=Cut.accepted _ _ _ _ _ _ _ _ _ raw cut0(and_left _ _ _ strong)b).
 pose(spent:=transitive _ _ _ _ (Clocks.after_application _ _ _ _ pred)(and_right _ _ _ strong)).
 pose(new:=transitive _ _ _ _ price(Double.mono _ _ _ spent)).
 pose(spine:=bin_left _ _ _ _ _ new);pose(tags:=bin_left _ _ _ _ _ spine).
 pose(A:=bin_right _ _ _ _ _ spine);pose(B:=bin_right _ _ _ _ _ new).
 pose(ca:=tag_field _ _ _ _(bin_left _ _ _ _ _ tags));pose(cb:=tag_field _ _ _ _(bin_right _ _ _ _ _ tags)).
 pose(shape:=and_left _ _ _ site);pose(caps:=Step.caps pr).
 pose(subject:=left_equality _ _ _ _ (and_left _ _ _ shape)(and_left _ _ _ caps)).
 pose(label:=left_equality _ _ _ _ (and_right _ _ _ shape)(and_left _ _ _(and_right _ _ _ caps))).
 pose(f:=bin_left _ _ _ _ _ subject);pose(u:=bin_right _ _ _ _ _ subject).
 constructor;[exact new|exact A|intros [];assumption|intros [];[exact(bin_left _ _ _ _ _ label)|exact(bin_right _ _ _ _ _ label)]|].
 unfold wires;repeat apply Conversion.cons_fit;first[assumption|apply Conversion.nil_fit].
Qed.
Print Assumptions original.
Print Assumptions from_details.
