(** Under one binder the weakened operand proof and shifted subject consume
    one successor in height. The child marks are a field of the parent marks. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticShiftPolynomial ArithmeticBinaryConstructors ArithmeticCallBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptDeletionWalk Require Import Invariant Services Abstraction Binder.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptPricedCuts Require Cut.
From ManuscriptRetainedEntry Require View.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Definition active d h:=Double.score(Succ d)h.
Definition height d h:=Double.score(active d h)h.
Record source G(a w:env)d h:Type:=Source{
 argument:le G(w 5)(Q d); marks:le G(w 6)(Q d); operand_key:le G(w 9)(Q d);
 subject:le G(a 6)(Q h); classifier:le G(a 7)(Q h); body_key:le G(a 8)(Q h); parent_marks:le G(w 10)(Q h)}.
Record cuts G(t:env)d h:Type:=Cuts{
 full:le G(t 1)(Q(active d h));label:le G(t 4)(Q(active d h));family:le G(t 2)(Q(active d h));
 lifted:le G(t 8)(Q(active d h))}.
Lemma produce G p a w t d h (site:View.data G p a w t)(caps:source G a w d h):cuts G t d h.
Proof.
 destruct(View.parent site)as [[[[env req]ranks]old]fits];pose(ev:=View.observed site).
 pose(raw:=model_at(raw_banks _ p env)10 ltac:(cbn;tauto)).
 pose(wires:=View.wire ev);pose(child:=and_right _ _ _ wires);pose(children:=and_right _ _ _ child).
 destruct caps as [arg mark key body cls k old_marks].
 pose(sf:=and_left _ _ _(View.physical ev)).
 pose(shifted:=Nested.square G(w 5)d(t 5)arg (ArithmeticShiftPolynomial.bound _ _ _ _ _ _ raw sf)).
 pose(parent:=and_left _ _ _ req).
 assert(parent_cut:derives G(cut p w(w 6)(w 10)(w 12))).
 { let rec field h := first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r] in field parent. }
 pose(mark_budget:=transitive _ _ _ _ mark(Double.bump 1 G d)).
 pose(parent_price:=Cut.accepted _ _ _ _ _ _ _(Succ d)h raw parent_cut mark_budget old_marks).
 pose(shape:=and_left _ _ _(and_right _ _ _(View.shape ev))).
 pose(label_price:=left_equality _ _ _ _ shape parent_price).
 constructor.
 - exact(Cut.accepted _ _ _ _ _ _ _ _ _ raw(and_left _ _ _ child)shifted body).
 - eapply transitive;[|exact label_price];apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound.
 - exact(Cut.accepted _ _ _ _ _ _ _ _ _ raw(and_right _ _ _ children)shifted cls).
 - eapply transitive;[exact(Nested.square _ _ _ _ key(View.square ev))|apply Double.mono,Double.operand].
Qed.
Print Assumptions produce.
