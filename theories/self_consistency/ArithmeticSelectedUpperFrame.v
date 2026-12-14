(** Original and destination selected observers may be independent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSelectedStampProgram ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame ArithmeticSelectedShiftRows ArithmeticSelectedUpperSyntax ArithmeticSelectedLowerFrame ArithmeticAdditionOrder ArithmeticOrderDeductions ArithmeticRankedCompactRows.
Module ArithmeticSelectedUpperFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSelectedUpperSyntax.ArithmeticSelectedUpperSyntax.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation fs:=(nat->term).
Local Abbreviation src:=ArithmeticRankedRedexCases.source.
Local Abbreviation tables:=ArithmeticSelectedLowerFrame.tables.
Local Abbreviation lift:=ArithmeticSelectedLowerFrame.lift.
Record state G p r (s:fs):=State { graphs:tables G p;row:ArithmeticSelectedShiftRows.source_row G p r s;
 mapped:ArithmeticRankedOccurrenceInduction.mapped G motive r p s }.
Arguments graphs {G p r s} _.
Arguments row {G p r s} _.
Arguments mapped {G p r s} _.
Definition move G p r s K f (v:ext G K f) (F:state G p r s):state K (ren f p) r (ren f s).
Proof.
 constructor;[exact (lift G p K f v (graphs F))| |].
 - constructor;[exact (ArithmeticSelectedGapStorage.lift G p K f v (ArithmeticSelectedShiftRows.tables0 (row F)))|intros i e;exact (v _ (ArithmeticSelectedShiftRows.bound (row F) i e))|].
   pose proof (v _ (ArithmeticSelectedShiftRows.certified (row F))) as O;unfold entry in O;rewrite fact_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename in O;exact O.
 - destruct r as [[]|[]|[]];try exact tt;destruct (mapped F) as [a b];pose proof (v _ a) as ma;pose proof (v _ b) as mb;cbn [motive ArithmeticRankedOccurrenceInduction.test] in ma,mb;rewrite action_rename in ma,mb;split;first [exact ma|exact mb].
Defined.
Definition request G p r s k i u (F:state G p r s) (H:derives G (input p (s 1) (src r s) (stamp r s) k i u)):ArithmeticSelectedShiftRows.request G p r s k (Add i (p 7)) u.
Proof. pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H))) as O;split;[|exact O].
 eapply ArithmeticSelectedShiftRows.depth;[eapply ArithmeticOrderDeductions.transitive;[eapply and_left;eapply and_right;exact H|exact (ArithmeticRankedCompactRows.field _ p _ _ _ _ _ _ 1 (ArithmeticSelectedShiftRows.certified (row F)))]|exact O].
Defined.
End ArithmeticSelectedUpperFrame.
Print Assumptions ArithmeticSelectedUpperFrame.move.
