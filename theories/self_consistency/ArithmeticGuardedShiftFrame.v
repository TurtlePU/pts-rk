(** One source occurrence and the exact offset query used at its children. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticCheckerFacts ArithmeticGuardedShiftStorage ArithmeticGuardedShiftSyntax ArithmeticSelectedShiftRows ArithmeticSelectedLowerFrame ArithmeticSelectedGapStorage.
Module ArithmeticGuardedShiftFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticGuardedShiftStorage.ArithmeticGuardedShiftStorage ArithmeticGuardedShiftSyntax.ArithmeticGuardedShiftSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation src:=ArithmeticRankedRedexCases.source.
Record state G p r (s:fs):=State { graphs:tables G p; locals:forall i,i<arity r->derives G (Le (s i) (p 0));
 parent:derives G (entry p (s 0) (s 1) (src r s) (stamp r s) (ArithmeticRankedRedexCases.grade r s) (flag r));premises:data G r p s;mapped:ArithmeticRankedOccurrenceInduction.mapped G motive r p s }.
Arguments graphs {G p r s} _.
Arguments locals {G p r s} _.
Arguments parent {G p r s} _.
Arguments premises {G p r s} _.
Arguments mapped {G p r s} _.
Definition move G p k s K f (m:ext G K f) (F:state G p k s):state K (ren f p) k (ren f s).
Proof.
 destruct F as [R B O D I];constructor;[exact (lift G p K f m R)|intros i e;exact (m _ (B i e))| | |].
 - pose proof (m _ O) as h;unfold entry in h;rewrite fact_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename in h;exact h.
 - destruct k as [[]|[]|[]];cbn [data] in D|-*.
   1-2:pose proof (m _ D) as h;rewrite ArithmeticCheckerFacts.fact_rename in h;cbn [map] in h;rewrite ArithmeticRankStampShiftFrame.source_rename in h;exact h.
   all:destruct D as [a b];pose proof (m _ a) as h;pose proof (m _ b) as z;unfold left,right,entry in h,z;rewrite fact_rename in h,z;split;[exact h|exact z].
 - destruct k as [[]|[]|[]];try exact tt;destruct I as [a b];pose proof (m _ a) as ma;pose proof (m _ b) as mb;cbn [motive ArithmeticRankedOccurrenceInduction.test] in ma,mb;rewrite action_rename in ma,mb;split;[exact ma|exact mb|exact ma|exact mb|exact ma|exact mb|exact ma|exact mb].
Defined.
Local Abbreviation priced p:=(ArithmeticGuardedShiftStorage.grade p (p 0)).
Definition row G p r s (F:state G p r s):ArithmeticSelectedShiftRows.source_row G (priced p) r s.
Proof. constructor;[exact (ArithmeticSelectedLowerFrame.destination (lower _ _ _ (graphs F) (reflexive G (p 0))))|exact (locals F)|exact (parent F)]. Defined.
Definition target p r (s:fs) u:=out p (s 1) u (stamp r s).
Lemma target_rename p r (s:fs) u f:rename_formula f (target p r s u)=target (ren f p) r (ren f s) (rename_term f u).
Proof. unfold target;rewrite out_rename,ArithmeticRankStampShiftFrame.stamp_rename;reflexivity. Qed.
Definition at_result G p n u v l (E:derives G (Eq u v)) (F:derives G (out p n u l)):derives G (out p n v l).
Proof. eapply ArithmeticFactTransport.transport;[|exact F];repeat split;first [exact E|apply eq_reflexivity|exact tt]. Defined.
End ArithmeticGuardedShiftFrame.
Print Assumptions ArithmeticGuardedShiftFrame.move.
