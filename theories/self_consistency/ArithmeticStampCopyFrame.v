(** Projection and transport of the strengthened simultaneous occurrence
    induction. The previous rank action is a direct projection. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionResult ArithmeticRankedOccurrenceInduction ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticStampCopyResult ArithmeticStampCopyMotive.
Module ArithmeticStampCopyFrame.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cop:=ArithmeticStampCopyMotive.action.
Local Abbreviation old:=ArithmeticRankedSubstitutionSyntax.action.
Local Abbreviation result:=ArithmeticStampCopyResult.output.
Definition forget G p d n t l g h (A:derives G (cop p d n t l g h)):derives G (old p d n t l g h).
Proof.
 apply ArithmeticRankedSubstitutionSyntax.introduce;intros K f v k j m x u H.
 pose proof (v _ A) as ar;rewrite ArithmeticStampCopyMotive.action_rename in ar;
 pose proof (ArithmeticStampCopyMotive.use K (ren f p) _ _ _ _ _ _ k j m x u ar H) as out.
 eapply ArithmeticStampCopyResult.open_output;[exact out|];intros J i q b w O;
 rewrite ArithmeticRankedSubstitutionResult.output_rename;
 apply (ArithmeticRankedSubstitutionResult.close _ _ _ _ _ _ q b);eapply and_left;exact O.
Defined.
Definition mapped G p r s:=ArithmeticRankedOccurrenceInduction.mapped G ArithmeticStampCopyMotive.motive r p s.
Definition project G p r s (I:mapped G p r s): ArithmeticRankedOccurrenceInduction.mapped G ArithmeticRankedSubstitutionSyntax.motive r p s.
Proof. destruct r as [bit|bit|bit];[exact tt| |];destruct I as [A B];split;apply forget;assumption. Defined.
Definition move G p r s K f (v:ext G K f) (I:mapped G p r s):mapped K (ren f p) r (ren f s).
Proof. destruct r as [[]|[]|[]];try exact tt;destruct I as [a b];pose proof (v _ a) as ma;pose proof (v _ b) as mb;cbn [ArithmeticStampCopyMotive.motive ArithmeticRankedOccurrenceInduction.test] in ma,mb;rewrite ArithmeticStampCopyMotive.action_rename in ma,mb;split;first [exact ma|exact mb]. Defined.
Definition target (p:fs) r s k m u:=result p k (source r s) (stamp r s) m u (grade r s) (flag r).
Lemma target_rename p r s k m u f:rename_formula f (target p r s k m u)=target (ren f p) r (ren f s) (rename_term f k) (rename_term f m) (rename_term f u).
Proof. unfold target;rewrite ArithmeticStampCopyResult.output_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename;reflexivity. Qed.
End ArithmeticStampCopyFrame.
Print Assumptions ArithmeticStampCopyFrame.project.
