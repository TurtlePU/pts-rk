(** Recover the room for every synchronized child directly from the
    four root coordinates. The cutoff is bounded by the source prefix
    address, even under arbitrarily many retained binders. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticRankedCompactRows
 ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyPositionWalk ArithmeticFusedOccurrenceCopyAddress.
Module ArithmeticFusedOccurrenceCopyPositionTrack.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation fs:=(nat->term). Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyPosition.model.
Local Abbreviation label:=ArithmeticFusedOccurrenceCopyPosition.label. Local Abbreviation at0:=ArithmeticFusedOccurrenceCopyPosition.addressed.
Local Abbreviation ad:=ArithmeticFusedOccurrenceCopyPositionWalk.address. Local Abbreviation cut:=ArithmeticFusedOccurrenceCopyPositionWalk.cut.
Local Abbreviation child:=ArithmeticFusedOccurrenceCopyPositionWalk.child. Local Abbreviation first:=ArithmeticFusedOccurrenceCopyAddress.first. Local Abbreviation second:=ArithmeticFusedOccurrenceCopyAddress.second.
Definition tracked Z B t l u b a k x e y c:=And(at0 Z(size B)t l u b a k x e y c)(And(Le e l)(And(Le y u)(And(Le c b)(Le k a)))).
Definition parent Z B m(s:fs):=tracked Z B(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)
 (binary(tag m)(s 6)(s 7))(label m(s 10)(s 11)(s 8)(s 9))(binary(tag m)(s 12)(s 13))(label m(s 16)(s 17)(s 14)(s 15)).
Definition down Z B m side(s:fs):=tracked Z B(s 0)(s 1)(s 2)(s 3)(ad side s)(cut m side s)(child side s 6)(child side s 8)(child side s 12)(child side s 14).
Definition root G B Z t l u b(H:derives G(at0 Z(size B)t l u b Zero Zero t l u b)):derives G(tracked Z B t l u b Zero Zero t l u b).
Proof. apply and_intro;[exact H|repeat first[apply and_intro|apply reflexive]]. Defined.
Definition needed m (i:term):=match m with AppNode=>Zero|_=>i end.
Definition trim m (s:fs) h:=match h with 11|17=>needed m(s h)|_=>s h end.
Definition fields G m g i l r B(H:derives G(Le(label m g i l r)B)):
 derives G(Le g B)*derives G(Le(needed m i)B)*derives G(Le l B)*derives G(Le r B).
Proof.
  pose(L:=ArithmeticRankedCompactRows.left_small G);pose(R:=ArithmeticRankedCompactRows.right_small G).
  destruct m;cbn [label needed] in *;repeat split;try apply zero.
  all:eapply transitive;[|exact H].
  all:first[apply L|eapply transitive;[apply L|apply L]|eapply transitive;[apply R|apply L]|eapply transitive;[apply L|apply R]|eapply transitive;[apply R|apply R]].
Defined.
Definition raw_parts G m l r B(H:derives G(Le(binary(tag m)l r)B)):derives G(Le l B)*derives G(Le r B).
Proof. split;eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact H|apply ArithmeticCallBounds.forget_successor,second_bound|exact H]. Defined.
Definition selected_depth G m side s(K:derives G(Le(s 5)(s 4))):derives G(Le(cut m side s)(ad side s)).
Proof.
 assert(P:forall t,derives G(Le(Succ(s 5))(Add(s 4)(Succ t)))).
 { intro t;eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|apply ArithmeticSuccessorDeductions.successor_monotone;eapply transitive;[exact K|apply ArithmeticAdditionCancellation.extend_right]]. }
 destruct m,side;cbn [cut ad next];first[apply P|apply ArithmeticCallBounds.forget_successor,P].
Defined.
Theorem descend G Z B m side s(M:derives G(model(size B)Z))(bounds:forall i,i<4->derives G(Le(s i)B))(H:derives G(parent Z B m s)):derives G(down Z B m side s).
Proof.
 pose(pos0:=and_left _ _ _ H);pose(span:=and_right _ _ _ pos0);pose(lim:=and_right _ _ _ H).
 pose(lab:=and_left _ _ _ lim);pose(tgt:=and_left _ _ _ (and_right _ _ _ lim));pose(new:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ lim)));
 pose(k:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ lim))).
 pose(num:=ArithmeticFusedOccurrenceCopyAddress.contained _ _ _ _ span).
 pose(raw:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ _ _)span).
 destruct(raw_parts G m(s 6)(s 7)(s 0)raw)as [a b].
 destruct(raw_parts G m(s 12)(s 13)(s 2)tgt)as [A C].
 destruct(fields G m(s 10)(s 11)(s 8)(s 9)(s 1)lab)as [[[g i]l]r].
 destruct(fields G m(s 16)(s 17)(s 14)(s 15)(s 3)new)as [[[v j]L]R].
 pose(S0:=trim m s);assert(rooms:forall h,h<18->derives G(Le(S0 h)B)).
 { intros h b0;do 18(destruct h as[|h];[first[apply bounds;lia|eapply transitive;[first[exact num|eapply transitive;[exact k|exact num]|exact a|exact b|exact A|exact C|exact g|exact i|exact l|exact r|exact v|exact j|exact L|exact R]|apply bounds;lia]]|]);lia. }
 pose(child_span:=ArithmeticFusedOccurrenceCopyAddress.children G(s 0)(s 4)(tag m)(s 6)(s 7)span).
 assert (address_room:derives G(Le(ad side s)(s 0))) by (destruct side;eapply ArithmeticFusedOccurrenceCopyAddress.contained;[eapply and_right|eapply and_left];exact child_span).
 pose(depth:=selected_depth G m side s k).
 apply and_intro.
 - pose(proof:=ArithmeticFusedOccurrenceCopyPositionWalk.descend G B Z m side S0 M rooms).
   assert(Cut:derives G(Le(cut m side s)B))by(eapply transitive;[exact depth|eapply transitive;[exact address_room|apply bounds;lia]]).
   destruct m,side;apply proof;[exact Cut|exact pos0|exact Cut|exact pos0|exact Cut|exact pos0|exact Cut|exact pos0|exact Cut|exact pos0|exact Cut|exact pos0].
 - destruct side;repeat first[apply and_intro|assumption].
Qed.
End ArithmeticFusedOccurrenceCopyPositionTrack.
Print Assumptions ArithmeticFusedOccurrenceCopyPositionTrack.descend.
