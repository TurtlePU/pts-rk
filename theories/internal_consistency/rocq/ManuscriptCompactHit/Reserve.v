(** Price deletion on a compacted child with two ordinary pass slots per
    degree. The disjoint source block is retained on the original tower. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticEquality ArithmeticTreeCodes ArithmeticNumeralExponent ArithmeticBoundedDigits ArithmeticTowerSyntax ArithmeticTermTowerBounds
 ArithmeticProductComparison ArithmeticMultiplicationLaws ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticExponentLaws
 ArithmeticSuccessorDeductions ArithmeticAdditionAssociativity ArithmeticSourceRootReserve ArithmeticNumeralDeductions
 ArithmeticSourceWindowBudget ArithmeticTowerFixedIteration ArithmeticSourceModelWitnesses ArithmeticTowerRowSyntax
 ArithmeticBoundedDigitSubstitution ArithmeticAdditionCancellation ArithmeticFiniteSetActions.
From ManuscriptPassSize Require SourceSlots TraceWindow RankWindow.
From ManuscriptPassRounds Require RoundSlot.
From ManuscriptRoundPropagation Require Room.
From ManuscriptCompactHit Require Children.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y:=(derives G(Le x y)).
Definition stride:=Exp(ArithmeticTreeCodes.numeral 12).
Definition stop start len m k:=Add(SourceSlots.source start len m)(Mul stride(Succ k)).
Lemma reserve G c m k (large:le G(ArithmeticTreeCodes.numeral 256)c)(nodes:le G m(Succ c))(rounds:le G k(Succ c)):
 le G(Add(Mul SourceSlots.block m)(Mul stride(Succ k)))(Mul c(Mul c c)).
Proof.
 eapply transitive with (t:=Add(Mul SourceSlots.block(Add c c))(Mul SourceSlots.block(Add c c))).
 - apply ArithmeticAdditionOrder.monotone;apply ArithmeticProductComparison.monotone.
   + apply reflexive.
   + eapply transitive;[apply successor_right,nodes|apply SourceSlots.twice,large].
   + apply ArithmeticExponentLaws.monotone,ArithmeticNumeralDeductions.order;lia.
   + eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,rounds|apply SourceSlots.twice,large].
 - eapply left_equality;[apply ArithmeticMultiplicationLaws.distribute_left|].
   eapply left_equality;[apply multiplication_left,arithmetic,exponent_successor|].
   eapply left_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
   eapply left_equality;[apply ArithmeticMultiplicationLaws.distribute_left|].
   eapply left_equality;[apply ArithmeticMultiplicationLaws.commutative|].
   apply ArithmeticProductComparison.monotone;[apply reflexive|apply SourceSlots.factor,large].
Qed.
Theorem fits G W R p c t len ht M b T start v m k
 (frame:derives G(RankWindow.input W R p c t len ht M b T start v))
 (nodes:le G m(Succ c))(rounds:le G k(Succ c)):le G(stop start len m k)ht.
Proof.
 pose(root:=and_left _ _ _(and_right _ _ _ frame)).
 pose(f:=and_right _ _ _(and_right _ _ _ frame)).
 unfold stop,SourceSlots.source.
 do 2(eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|]).
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone|
 exact(and_right _ _ _(and_right _ _ _(and_right _ _ _ f)))].
 exact(reserve _ _ _ _ (ArithmeticSourceRootReserve.large _ _ _ _ _(and_left _ _ _ frame)(and_right _ _ _ root))nodes rounds).
Qed.
Definition bill v:=ArithmeticFiniteSetActions.capacity(Succ(Room.marks(Children.width v))).
(** The second stage runs the ordinary 1280/1536/1792 allocation with
    the compact child's full checker width as its base. *)
Theorem local_bill G v:le G(bill v)(it 4096 v).
Proof.
 pose(S:=Room.size G(Children.width v)(Room.marks(Children.width v))(reflexive _ _)).
 eapply transitive;[exact S|];unfold Children.width;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Local Abbreviation rn:=rename_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation segment:=ArithmeticTowerSyntax.segment.
Definition middle i:=Add i RoundSlot.rate.
Definition following i:=Add i stride.
Lemma first_room G i:le G(ArithmeticTowerFixedIteration.advance 2048 i)(middle i).
Proof. eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 apply right_equality with(t:=Add i(ArithmeticTreeCodes.numeral 2048));[apply addition_right,symmetry;exact(ArithmeticNumeralExponent.power 11 G)|apply reflexive]. Qed.
Lemma second_room G i:le G(ArithmeticTowerFixedIteration.advance 2048(middle i))(following i).
Proof.
 unfold middle,following;eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 apply ArithmeticAdditionOrder.right_monotone.
 eapply right_equality;[apply symmetry,arithmetic,exponent_successor|].
 eapply right_equality;[apply addition_right,symmetry;exact(ArithmeticNumeralExponent.power 11 G)|apply reflexive].
Qed.
Theorem with_middle G ht M b T i v w Z
 (tower:derives G(segment ht M b T))(end_fits:le G(following i)ht)
 (old:derives G(digit T b i v))(next:derives G(digit T b(following i)w))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall mid,
 derives J(digit(rn f T)(rn f b)(middle(rn f i))mid)->
 le J(ArithmeticFiniteSetActions.capacity(Succ(Children.width(rn f v))))mid->
 le J(ArithmeticFiniteSetActions.capacity(Succ(Room.marks mid)))(rn f w)->derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(order:le G(middle i)(following i))by
   (apply ArithmeticAdditionOrder.right_monotone,ArithmeticExponentLaws.step).
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ tower(transitive _ _ _ _ order end_fits)).
 intros J f mid move bound found.
 pose proof(move _ tower)as sg;rewrite ArithmeticTowerRowSyntax.segment_rename in sg.
 pose proof(move _ old)as o;pose proof(move _ next)as n;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in o,n.
 change(rn f(following i))with(following(rn f i)) in n.
 change(rn f(middle i))with(middle(rn f i))in found.
 apply(use J f move mid found).
 - eapply transitive;[apply Children.storage|].
   exact(ArithmeticSourceWindowBudget.repeated 2048 J _ _ _ _ _ _ _ _ sg (first_room J(rn f i))
       (move _ (transitive _ _ _ _ order end_fits)) o found).
 - eapply transitive;[apply Room.size,reflexive|].
   exact(ArithmeticSourceWindowBudget.repeated 2048 J _ _ _ _ _ _ _ _ sg(second_room J(rn f i))(move _ end_fits)found n).
Qed.
Print Assumptions fits.
Print Assumptions local_bill.
Print Assumptions with_middle.
