(** Read the bounds and both child certificates corresponding to a concrete
    stamped occurrence, independently of its graded-redex observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeDeductions ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedLabelCeiling ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticRankedLabelViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation actual:=ArithmeticRankedLabelCeiling.actual.
Local Abbreviation fs:=(nat->term).
Definition children Z V B k (s:fs):=match k with Leaf _=>Eq Zero Zero|_=>And (actual Z V B (s 2) (s 4)) (actual Z V B (s 3) (s 5)) end.
Definition row Z V B k s:=And (Le (grade k s) B) (And (Le (ArithmeticRankedLabelCeiling.domain k s) B) (children Z V B k s)).
Local Ltac different E:=solve [apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
Local Ltac component E:=
 first [exact E|eapply ArithmeticBinaryConstructors.binary_first;exact E|eapply ArithmeticBinaryConstructors.binary_second;exact E|
 eapply ArithmeticPairDeductions.first;exact E|eapply ArithmeticPairDeductions.second;exact E|
 eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.first;exact E|eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.first;exact E|
 eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;exact E|eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.second;exact E].
Theorem view G V Z B k s (M:derives G (ArithmeticRankedLabelCeiling.model V Z))
 (O:derives G (actual Z V B (source k s) (stamp k s))):derives G (row Z V B k s).
Proof.
 eapply (ArithmeticRankedLabelCeiling.invert G V Z B _ _ _ M O).
 intros K f m q w eb et el test data;cbn [rename_formula] in et,el.
 rewrite ArithmeticRankStampShiftFrame.source_rename in et;rewrite ArithmeticRankStampShiftFrame.stamp_rename in el.
 destruct k as [[]|[]|[]],q as [[]|[]|[]];try different et.
 all:unfold row,children;cbn [grade ArithmeticRankedLabelCeiling.domain rename_formula rename_term];rewrite ?ArithmeticRankedLabelCeiling.actual_rename,?ArithmeticRankedLabelCeiling.actual_rename;apply and_intro;[|apply and_intro].
 all:try apply zero;try apply eq_reflexivity.
 all:try solve [eapply left_equality;[component el|eapply right_equality;[exact eb|first [eapply and_left;exact test|eapply and_left;eapply and_right;exact test]]]].
 all:destruct data as [L R];apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact L]|eapply ArithmeticFactTransport.transport;[|exact R]];repeat split;first [exact eb|component et|component el|exact tt].
Qed.
End ArithmeticRankedLabelViews.
Print Assumptions ArithmeticRankedLabelViews.view.
