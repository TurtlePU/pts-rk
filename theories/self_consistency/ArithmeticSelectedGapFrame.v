(** One source occurrence and the exact offset query used at its children. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage.
Module ArithmeticSelectedGapFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSelectedGapSyntax.ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage.ArithmeticSelectedGapStorage.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation src:=ArithmeticRankedRedexCases.source.
Record state G p r (s:fs):=State { graphs:tables G p; locals:forall i,i<arity r->derives G (Le (s i) (p 0));
 parent:derives G (entry p (s 0) (s 1) (src r s) (stamp r s) (grade r s) (flag r));mapped:ArithmeticRankedOccurrenceInduction.mapped G motive r p s }.
Arguments graphs {G p r s} _.
Arguments locals {G p r s} _.
Arguments parent {G p r s} _.
Arguments mapped {G p r s} _.
Definition move G p r s K f (v:ext G K f) (F:state G p r s):state K (ren f p) r (ren f s).
Proof. constructor;[exact (lift G p K f v (graphs F))|intros i e;exact (v _ (locals F i e))| |].
 - pose proof (v _ (parent F)) as h;unfold entry in h;rewrite fact_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename in h;exact h.
 - destruct r as [[]|[]|[]];try exact tt;destruct (mapped F) as [a b];pose proof (v _ a) as ma;pose proof (v _ b) as mb;cbn [motive ArithmeticRankedOccurrenceInduction.test] in ma,mb;rewrite action_rename in ma,mb;split;first [exact ma|exact mb].
Defined.
Definition src_bound G p r s (F:state G p r s) i:derives G (Le (nth i [s 0;s 1;src r s;stamp r s;grade r s;flag r] Zero) (scalar p)).
Proof. eapply transitive;[exact (ArithmeticRankedCompactRows.field _ p _ _ _ _ _ _ i (parent F))|apply old]. Defined.
Definition local_bound G p r s (F:state G p r s) i (e:i<arity r):derives G (Le (s i) (scalar p)).
Proof. eapply transitive;[exact (locals F i e)|apply old]. Defined.
Definition target p r (s:fs) i u:=out p (s 1) i u (stamp r s).
Lemma target_rename p r (s:fs) i u f:rename_formula f (target p r s i u)=target (ren f p) r (ren f s) (rename_term f i) (rename_term f u).
Proof. unfold target;rewrite out_rename,ArithmeticRankStampShiftFrame.stamp_rename;reflexivity. Qed.
Definition at_result G p n i u v l (E:derives G (Eq u v)) (F:derives G (out p n i u l)):derives G (out p n i v l).
Proof. eapply ArithmeticFactTransport.transport;[|exact F];repeat split;first [exact E|apply eq_reflexivity|exact tt]. Defined.
End ArithmeticSelectedGapFrame.
Print Assumptions ArithmeticSelectedGapFrame.move.
