(** Original and destination selected observers may be independent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSelectedStampProgram ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame ArithmeticSelectedShiftRows ArithmeticSelectedLowerSyntax.
Module ArithmeticSelectedLowerFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSelectedLowerSyntax.ArithmeticSelectedLowerSyntax.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation fs:=(nat->term).
Local Abbreviation src:=ArithmeticRankedRedexCases.source.
Record tables G (p:fs):=Tables { destination:ArithmeticSelectedGapStorage.tables G p; before_model:derives G (ArithmeticSelectedStampProgram.model (p 11) (p 14) (Succ(p 13)) (p 12));
 before_syntax:derives G (ArithmeticCheckerFacts.model (p 13) (p 14) (Succ(p 13)));offset_syntax:derives G (ArithmeticCheckerFacts.model (p 4) (p 5) (Succ(p 4))) }.
Arguments destination {G p} _.
Arguments before_model {G p} _.
Arguments before_syntax {G p} _.
Arguments offset_syntax {G p} _.
Definition lift G p K f (v:ext G K f) (T:tables G p):tables K (ren f p).
Proof. constructor;[exact (ArithmeticSelectedGapStorage.lift G p K f v (destination T))|pose proof (v _ (before_model T)) as z;rewrite ArithmeticSelectedStampProgram.model_rename in z;exact z|pose proof (v _ (before_syntax T)) as z;rewrite ArithmeticCheckerFacts.model_rename in z;exact z|pose proof (v _ (offset_syntax T)) as z;rewrite ArithmeticCheckerFacts.model_rename in z;exact z]. Defined.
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
Definition request G p r s k i u (H:derives G (input p (s 1) (src r s) (stamp r s) k i u)):ArithmeticSelectedShiftRows.request G p r s k i u.
Proof. pose proof (and_right _ _ _ (and_right _ _ _ H)) as O;split;[eapply ArithmeticSelectedShiftRows.low;[eapply and_left;exact H|exact O]|exact O]. Defined.
End ArithmeticSelectedLowerFrame.
Print Assumptions ArithmeticSelectedLowerFrame.move.
