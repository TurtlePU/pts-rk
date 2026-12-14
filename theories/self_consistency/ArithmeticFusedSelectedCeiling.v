(** Every literal grade occurring in a ranked term is a field of a
    smaller clause of the same observer. One ceiling therefore covers
    independently chosen original and operand stamps. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedCompactRows ArithmeticRankedLabelCeiling ArithmeticRankedLabelViews ArithmeticStampCeilingRows
 ArithmeticRankedOccurrenceInduction ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedCeiling.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ceil:=ArithmeticRankedLabelCeiling.model.
Local Abbreviation seen:=ArithmeticRankedLabelCeiling.actual.
Local Abbreviation size:=ArithmeticStampCeilingRows.size.
Definition slots (V Z R m B W Q:term) (i:nat):=match i with 0=>V|1=>Z|2=>R|3=>m|4=>B|5=>W|_=>Q end.
Definition action (p:fs) (d n t l g h:term):=seen (p 6)(p 5)(p 4)t l.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive action
 (fun p d n t l g h=>ArithmeticCheckerFacts.fact_bounded _ _ _ _)
 (fun p q d n t l g h E=>ltac:(unfold action;rewrite (E 6),(E 5),(E 4);reflexivity))
 (fun p d n t l g h f=>ArithmeticRankedLabelCeiling.actual_rename _ _ _ _ _ f)
 (fun p d n t l g h f=>ArithmeticRankedLabelCeiling.actual_subst _ _ _ _ _ f).
Definition local G p (Q:derives G (ceil (p 5)(p 6))) (B:derives G (Le (p 0)(p 4)))
 (W:derives G (Le (size (p 4))(p 5))):ArithmeticRankedOccurrenceInduction.local G motive p.
Proof.
 intros k s d n t l g h fields ed en et el eg eh guards children smaller row.
 pose (source_bound:=ArithmeticRankedCompactRows.field G p d n t l g h 2 row).
 pose (label_bound:=ArithmeticRankedCompactRows.field G p d n t l g h 3 row).
 assert (pay:derives G (Le (ArithmeticRankedLabelCeiling.query (p 4)(source k s)(stamp k s))(p 5))).
 { eapply ArithmeticStampCeilingRows.pay;[exact W|apply reflexive| |].
   - eapply left_equality;[apply symmetry;exact et|eapply transitive;[exact source_bound|exact B]].
   - eapply left_equality;[apply symmetry;exact el|eapply transitive;[exact label_bound|exact B]]. }
 assert (gr:derives G (Le (grade k s)(p 4))).
 { eapply left_equality;[apply symmetry;exact eg|eapply transitive;[exact (ArithmeticRankedCompactRows.field G p d n t l g h 4 row)|exact B]]. }
 assert (dom:derives G (Le (ArithmeticRankedLabelCeiling.domain k s)(p 4))).
 { destruct k as [[]|[]|[]];try apply zero. all: eapply transitive;[exact (fields 10 ltac:(cbn;lia))|exact B]. }
 assert (hh:derives G (ArithmeticRankedLabelViews.children (p 6)(p 5)(p 4)k s)).
 { destruct k as [[]|[]|[]];try apply eq_reflexivity;destruct smaller as [L R];apply and_intro;assumption. }
 eapply ArithmeticFactTransport.transport;[|exact (ArithmeticStampCeilingRows.install G (p 5)(p 6)(p 4) k s Q pay gr dom hh)].
 repeat first [split|apply eq_reflexivity|exact et|exact el|exact tt].
Defined.
Theorem from_rank G V Z R m B W Q d n t l g h
 (M:derives G (model V R m Z))(row:derives G (fact Z V d n t l g h))
 (C:derives G (ceil W Q))(b:derives G (Le V B))(space:derives G (Le (size B) W)):
 derives G (seen Q W B t l).
Proof.
 eapply (ArithmeticRankedOccurrenceInduction.run G motive (slots V Z R m B W Q) d n t l g h);[exact M| |exact row].
 intros K f v;eapply local;[pose proof (v _ C) as ca;rewrite ArithmeticRankedLabelCeiling.model_rename in ca;exact ca|exact (v _ b)|exact (v _ space)].
Qed.
End ArithmeticFusedSelectedCeiling.
Print Assumptions ArithmeticFusedSelectedCeiling.from_rank.
