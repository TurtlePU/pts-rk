(** Install the two source queries simultaneously at the actual physical
    image. All source witnesses fit by the original typing. The two copied
    terms and stamps fit by the certified action that produced them. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticStructuralCallBounds ArithmeticPairDeductions ArithmeticBinaryConstructors
 ArithmeticCallBounds ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSuccessorDeductions ArithmeticContextInsertionSyntax ArithmeticOccurrenceCopyDescent
 ArithmeticSelectedStampWitness ArithmeticRankedRedexProgram ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedSpineSyntax
 ArithmeticFusedSelectedSpineRows ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable.
Module ArithmeticFusedSelectedQueryCopy.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFusedSelectedQuerySource.ArithmeticFusedSelectedQuerySource.
Local Abbreviation fs:=(nat->term). Local Abbreviation old_width:=ArithmeticFusedSelectedSpineSyntax.width.
Local Abbreviation data:=ArithmeticFusedSelectedSpineSyntax.data. Local Abbreviation cell:=ArithmeticFusedSelectedQuery.cell.
Local Abbreviation code:=ArithmeticFusedSelectedQuery.code. Local Abbreviation bk:=ArithmeticFusedSelectedQueryTable.book.
Definition includes_source G X w:derives G(Le(old_width X)(width X w)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition outputs G X w s (S:derives G(source X w s)):derives G (And (Le(values s)(width X w))(Le(labels s)(width X w))).
Proof.
 pose (cp:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ S))).
 pose (val:=ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ _ _ _ 3 (and_left _ _ _ cp))).
 pose (lab:=ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound _ _ _ _ _ 4 (and_right _ _ _ cp))).
 assert (joint:derives G(Le(Add(w 8)(w 10))(width X w))) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]).
 apply and_intro;[eapply transitive;[exact val|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact joint]]|
 eapply transitive;[exact lab|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact joint]]].
Defined.
Definition all_fields G X w s (S:derives G(source X w s)):forall i,i<22->derives G(Le (s i)(width X w)).
Proof.
 pose (old:=ArithmeticFusedSelectedSpineRows.field_types G X (w 0)(w 1)(s 0)(s 1)(s 2)(data s)(and_left _ _ _ (and_right _ _ _ S))).
 intro i;destruct (Compare_dec.lt_dec i 17).
 - intro h;eapply transitive;[|apply includes_source]. specialize (old i l).
   do 17(destruct i as [|i];[exact old|]);lia.
 - intro h;pose (out:=outputs _ _ _ _ S);pose (va:=and_left _ _ _ out);pose (la:=and_right _ _ _ out).
   assert (pair:derives G(Le (ArithmeticTreeCodes.pair_term (s 19)(s 20))(width X w)))
    by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact la]).
   do 17(destruct i as [|i];[lia|]);destruct i as [|[|[|[|[|i]]]]];try lia.
   + eapply transitive;[|exact va];apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound.
   + eapply transitive;[|exact va];apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound.
   + eapply transitive;[|exact pair];apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound.
   + eapply transitive;[|exact pair];apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
   + eapply transitive;[|exact la];apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound.
Defined.
Definition code_room G X w s bit (S:derives G(source X w s)):derives G(Le(key bit w s)(cap X w)).
Proof.
 pose (bound:=all_fields _ _ _ _ S);pose (out:=outputs _ _ _ _ S).
 assert (n:derives G(Le (w 3)(width X w))) by (eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticCallBounds.forget_successor,reflexive).
 assert (one:derives G(Le (Succ Zero)(width X w))) by (eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticSuccessorDeductions.successor_monotone,zero).
 destruct bit;unfold key,cap,code;cbn zeta;repeat first [exact n|exact one|exact (and_left _ _ _ out)|exact (and_right _ _ _ out)|apply zero|apply reflexive|apply bound;lia|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
Definition put G X w p s (bit:bool) (M:derives G(bk X w(p 29)))(C:p 30=cap X w)(S:derives G(source X w s)):
 derives G(if bit then cell p Zero (w 3)(s 17)(s 19)(data s 3)(data s 5)
 else cell p (Succ Zero)(w 3)(values s)(labels s)(data s 3)(data s 5)).
Proof.
 pose (k:=key bit w s).
 assert (found:derives G(ArithmeticFusedSelectedQueryTable.value X w k)).
 { eapply (ArithmeticFusedSelectedQueryTable.pack G X w bit k s);[apply and_intro;[apply eq_reflexivity|exact S]|exact (all_fields _ _ _ _ S)]. }
 pose (room:=code_room _ _ _ _ bit S).
 destruct bit;cbn zeta;eapply ArithmeticFusedSelectedQuery.install with (A:=ArithmeticFusedSelectedQueryTable.predicate X w);
 [rewrite C;exact M|rewrite C;exact room|rewrite ArithmeticFusedSelectedQueryTable.predicate_inst;exact found|
  rewrite C;exact M|rewrite C;exact room|rewrite ArithmeticFusedSelectedQueryTable.predicate_inst;exact found].
Defined.
Theorem both G X w p s (M:derives G(bk X w(p 29)))(C:p 30=cap X w)(S:derives G(source X w s)):
 derives G(And (cell p Zero (w 3)(s 17)(s 19)(data s 3)(data s 5))
 (cell p (Succ Zero)(w 3)(values s)(labels s)(data s 3)(data s 5))).
Proof. apply and_intro;[exact (put _ _ _ _ _ true M C S)|exact (put _ _ _ _ _ false M C S)]. Qed.
End ArithmeticFusedSelectedQueryCopy.
Print Assumptions ArithmeticFusedSelectedQueryCopy.both.
