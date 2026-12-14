(** Sizes at the three literal output wires of a retained abstraction.
    The rebuilt six certificate contains the two ranks, annotation, body,
    family and the selected child proof, in that order. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticBinaryConstructors
 ArithmeticPairDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Double Pricing.
From ManuscriptPricedJoin Require Key.
From ManuscriptDeletionWalk Require Abstraction.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Record components G(a t:env) S M T:Type:=Components {
 annotation:le G(t 0)S;
 subject:le G(t 1)S;
 marks:le G(t 4)M;
 family:le G(t 2)T;
 domain_rank:le G(a 3)M;
 body_rank:le G(a 4)M
}.
Local Definition first G tag x y b (bound:le G(binary tag x y)b):le G x b:=
 transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.first_bound G tag x y))bound.
Local Definition second G tag x y b (bound:le G(binary tag x y)b):le G y b:=
 transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticBinaryConstructors.second_bound G tag x y))bound.
Local Definition field G tag x b (bound:le G(unary tag x)b):le G x b:=
 transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G(atom tag)x))bound.
Theorem fields G a w t S M T (view:derives G(Abstraction.shapes a w t))
 (out:le G(w 11)S)(labels:le G(w 12)M)(classifier:le G(w 13)T):components G a t S M T.
Proof.
 pose(rem:=and_right _ _ _ view).
 pose(s:=left_equality _ _ _ _(and_left _ _ _ view)out).
 pose(l:=left_equality _ _ _ _(and_left _ _ _ rem)labels).
 pose(c:=left_equality _ _ _ _(and_right _ _ _ rem)classifier).
 pose(grades:=first _ _ _ _ _ l).
 exact(Components _ _ _ _ _ _ (first _ _ _ _ _ s)(second _ _ _ _ _ s)(second _ _ _ _ _ l)(second _ _ _ _ _ c)
  (field _ _ _ _ (first _ _ _ _ _ grades))(field _ _ _ _ (second _ _ _ _ _ grades))).
Qed.
Definition key(a t:env)q:=TypingProgram.node CAbstraction[a 3;a 4;t 0;t 1;t 2;q].
Lemma written a w t q:key a t q=Pricing.written SubjectTags.lambda_case(Abstraction.destination a w t q).
Proof. reflexivity. Qed.
Definition height:=Storage.steps 17.
Local Definition syntax:=Key.unary_key CAbstraction
 (fold_right Key.pair (Key.symbol GEmpty)(map Key.field [0;1;2;3;4;5])).
Lemma exact_fee:Key.fee syntax=17. Proof. reflexivity. Qed.
Theorem charge G a w t q h (view:derives G(Abstraction.shapes a w t))
 (out:le G(w 11)(Q h))(labels:le G(w 12)(Q h))(classifier:le G(w 13)(Q h))(selected:le G q(Q h)):
 le G(key a t q)(Q(height h)).
Proof.
 destruct(fields G a w t _ _ _ view out labels classifier)as [A s m T i j].
 pose(v:=RoundLogic.fields[a 3;a 4;t 0;t 1;t 2;q](fun _=>Zero)).
 apply(Key.paid syntax G v h);intros [|[|[|[|[|[|idx]]]]]];first[assumption|apply zero].
Qed.
Definition child_caps(w:env) S M T:=And(Le(w 11)S)(And(Le(w 12)M)(Le(w 13)T)).
Theorem inherit G a w t S M T (view:derives G(Abstraction.shapes a w t))(cap:derives G(child_caps w S M T)):
 derives G(child_caps(Abstraction.state a w t)S M T).
Proof.
 destruct(fields G a w t _ _ _ view(and_left _ _ _ cap)(and_left _ _ _(and_right _ _ _ cap))(and_right _ _ _(and_right _ _ _ cap)))
 as [annotation0 subject0 marks0 family0 domain0 body0].
 exact(and_intro _ _ _ subject0(and_intro _ _ _ marks0 family0)).
Qed.
Theorem from_caps G a w t q h c z (view:derives G(Abstraction.shapes a w t))
 (cap:derives G(child_caps w(Q h)(Q h)(Q h)))(selected:le G q(Q c))(parent_height:le G h z)(child_height:le G c z):
 le G(key a t q)(Q(height z)).
Proof.
 pose(up:=fun x(b:le G x(Q h))=>transitive _ _ _ _ b(Double.mono _ _ _ parent_height)).
 exact(charge G a w t q z view(up _ (and_left _ _ _ cap))(up _ (and_left _ _ _(and_right _ _ _ cap)))
  (up _ (and_right _ _ _(and_right _ _ _ cap)))(transitive _ _ _ _ selected(Double.mono _ _ _ child_height))).
Qed.
Print Assumptions fields.
Print Assumptions charge.
Print Assumptions inherit.
Print Assumptions from_caps.
