(** Rank evidence and both original children stay attached to the source of
    the raw substitution, even when the output is a shifted argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticClauseRenaming ArithmeticInductionSyntax ArithmeticSelectedShiftRows ArithmeticSelectedLowerFrame ArithmeticSelectedGapStorage.
Module ArithmeticStampCopyLexicalFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticStampCopyLexicalStorage.ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax.ArithmeticStampCopyLexicalSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation src:=ArithmeticRankedRedexCases.source.
Record frame G A p r (s:fs):=State { graphs:tables G p; locals:forall i,i<arity r->derives G (Le (s i) (p 0));
 parent:derives G (entry p (s 0) (s 1) (src r s) (stamp r s) (ArithmeticRankedRedexCases.grade r s) (flag r));premises:data G r p s;mapped:ArithmeticRankedOccurrenceInduction.mapped G A r p s }.
Arguments graphs {G A p r s} _.
Arguments locals {G A p r s} _.
Arguments parent {G A p r s} _.
Arguments premises {G A p r s} _.
Arguments mapped {G A p r s} _.
Definition frame_move G A p k s K f (m:ext G K f) (F:frame G A p k s):frame K A (ren f p) k (ren f s).
Proof.
 destruct F as [R B O D I];constructor;[exact (lift G p K f m R)|intros i e;exact (m _ (B i e))| | |].
 - pose proof (m _ O) as h;unfold entry in h;rewrite fact_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename in h;exact h.
 - destruct k as [[]|[]|[]];cbn [data] in D|-*.
   1-2:pose proof (m _ D) as h;rewrite ArithmeticCheckerFacts.fact_rename in h;cbn [map] in h;rewrite ArithmeticRankStampShiftFrame.source_rename in h;exact h.
   all:destruct D as [a b];pose proof (m _ a) as h;pose proof (m _ b) as z;unfold left,right,entry in h,z;rewrite fact_rename in h,z;split;[exact h|exact z].
 - destruct k as [[]|[]|[]];try exact tt;destruct I as [a b];pose proof (m _ a) as ma;pose proof (m _ b) as mb;rewrite ArithmeticRankedOccurrenceInduction.test_rename in ma,mb;split;[exact ma|exact mb|exact ma|exact mb|exact ma|exact mb|exact ma|exact mb].
Defined.
Definition state G mode:=frame G (motive mode).
Definition move G mode:=frame_move G (motive mode).
Definition next_now G p j x y (T:tables G p) (B:derives G (Le (Succ j) (p 0))) (O:derives G (shifted p j x)) (H:derives G (ArithmeticCheckerFacts.fact (p 5) (Succ(p 4)) ArithmeticCheckerProgram.Shift [Zero;x;y])):derives G (shifted p (Succ j) y).
Proof.
 set (f:=fun i:nat=>i);assert (v:ext G G f) by (intros A a;unfold f;rewrite ArithmeticInductionSyntax.rename_identity;exact a).
 assert (b:derives G (Le (Succ j) (ren f p 0))) by (unfold ren,f;rewrite ArithmeticClauseRenaming.term_identity;exact B).
 assert (o:derives G (shifted (ren f p) j x)) by (unfold shifted,ren,f;rewrite !ArithmeticClauseRenaming.term_identity;exact O).
 assert (h:derives G (ArithmeticCheckerFacts.fact (ren f p 5) (Succ(ren f p 4)) ArithmeticCheckerProgram.Shift [Zero;x;y])) by (unfold ren,f;rewrite !ArithmeticClauseRenaming.term_identity;exact H).
 pose proof (advance T G f v j x y b o h) as res;unfold shifted,ren,f in res;rewrite !ArithmeticClauseRenaming.term_identity in res;exact res.
Defined.
Definition update G m p j i u v a b (E:derives G (Eq u v)) (A:derives G (Eq a b)) (O:derives G (out m p j i u a)):derives G (out m p j i v b).
Proof. destruct m; eapply ArithmeticFactTransport.transport;[|exact O| |exact O];repeat split;first [exact E|exact A|apply eq_reflexivity|exact tt]. Defined.
End ArithmeticStampCopyLexicalFrame.
Print Assumptions ArithmeticStampCopyLexicalFrame.move.
