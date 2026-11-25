(** Every output of the literal raw substitution has a simultaneous ranked
    decoration and an exact structural copy of the source decorations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticSelectedStampProgram ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionLeaves ArithmeticRankedSubstitutionNodes ArithmeticRankedSubstitution ArithmeticStampCopyResult ArithmeticStampCopyMotive ArithmeticStampCopyFrame ArithmeticStampCopyStorage ArithmeticStampCopyNodes ArithmeticStampCopyLeafRows.
Module ArithmeticStampCopySubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionRequest.ArithmeticRankedSubstitutionRequest.
Local Abbreviation src:=ArithmeticRankedRedexCases.source.
Local Abbreviation op:=ArithmeticStampCopyResult.output.
Local Abbreviation tables:=ArithmeticStampCopyStorage.tables.
Local Abbreviation mapped:=ArithmeticStampCopyFrame.mapped.
Lemma op_bind p x k t l m u g h:op (sub (replace_zero x) (ren S p)) k t l m u g h=op p k t l m u g h.
Proof. apply ArithmeticStampCopyResult.output_ext;intro i;apply instantiate_shift_term. Qed.
Definition change G p k t l m u g h t' l' g' h' (et:derives G (Eq t t')) (el:derives G (Eq l l')) (eg:derives G (Eq g g')) (eh:derives G (Eq h h')) (F:derives G (op p k t l m u g h)):derives G (op p k t' l' m u g' h').
Proof.
 pose proof (eq_subst G t t' (op (ren S p) (shift_term k) (Var 0) (shift_term l) (shift_term m) (shift_term u) (shift_term g) (shift_term h))) as qt;unfold inst in qt;rewrite !ArithmeticStampCopyResult.output_subst,!op_bind in qt;cbn [subst_term replace_zero] in qt;rewrite !instantiate_shift_term in qt.
 pose proof (eq_subst G l l' (op (ren S p) (shift_term k) (shift_term t') (Var 0) (shift_term m) (shift_term u) (shift_term g) (shift_term h))) as ql;unfold inst in ql;rewrite !ArithmeticStampCopyResult.output_subst,!op_bind in ql;cbn [subst_term replace_zero] in ql;rewrite !instantiate_shift_term in ql.
 pose proof (eq_subst G g g' (op (ren S p) (shift_term k) (shift_term t') (shift_term l') (shift_term m) (shift_term u) (Var 0) (shift_term h))) as qg;unfold inst in qg;rewrite !ArithmeticStampCopyResult.output_subst,!op_bind in qg;cbn [subst_term replace_zero] in qg;rewrite !instantiate_shift_term in qg.
 pose proof (eq_subst G h h' (op (ren S p) (shift_term k) (shift_term t') (shift_term l') (shift_term m) (shift_term u) (shift_term g') (Var 0))) as qh;unfold inst in qh;rewrite !ArithmeticStampCopyResult.output_subst,!op_bind in qh;cbn [subst_term replace_zero] in qh;rewrite !instantiate_shift_term in qh.
 exact (qh eh (qg eg (ql el (qt et F)))).
Defined.
Definition literal G p r s k j m x u (F:request G p r s k j m x u) (T:tables G p) (I:mapped G p r s):derives G (ArithmeticStampCopyFrame.target p r s k m u).
Proof. destruct r as [bit|bit|bit];[exact (ArithmeticStampCopyLeafRows.run G p bit s k j m x u F T)|exact (ArithmeticStampCopyNodes.run G p true bit s k j m x u F T I)|exact (ArithmeticStampCopyNodes.run G p false bit s k j m x u F T I)]. Defined.
Definition local G p (R:resources G p) (C:tables G p):ArithmeticRankedOccurrenceInduction.local G ArithmeticStampCopyMotive.motive p.
Proof.
 intros r s d n t l g h B ed en et el eg eh T D I O.
 assert (F:state G p r s).
 { constructor;[exact R|exact B|exact T| |exact D|exact (ArithmeticStampCopyFrame.project G p r s I)]. eapply ArithmeticFactTransport.transport;[|exact O];repeat split;first [apply symmetry;assumption|exact tt]. }
 eapply ArithmeticStampCopyMotive.introduce;intros K f b k j m x u req. pose proof (b _ et) as ee;cbn [rename_formula] in ee;rewrite ArithmeticRankStampShiftFrame.source_rename in ee;pose proof (b _ el) as ll;cbn [rename_formula] in ll;rewrite ArithmeticRankStampShiftFrame.stamp_rename in ll.
 pose (q:=ren f p);pose (ss:=ren f s);pose proof (ArithmeticRankedSubstitution.align K q r ss _ _ _ _ k j m x u (move G p r s K f b F) req (b _ ed) (b _ en) ee ll) as ask.
 pose proof (b _ eg) as gg;cbn [rename_formula] in gg;rewrite ArithmeticRankStampShiftFrame.grade_rename in gg;pose proof (b _ eh) as hh;cbn [rename_formula] in hh;rewrite ArithmeticRankStampShiftFrame.flag_rename in hh.
 exact (change K q k _ _ m u _ _ _ _ _ _ ee ll gg hh (literal K q r ss k j m x u ask (ArithmeticStampCopyStorage.lift G p K f b C) (ArithmeticStampCopyFrame.move G p r s K f b I))).
Defined.
Theorem substitute G p d n t l g h k j m x u (M:derives G (model_at p)) (R:resources G p) (C:tables G p)
 (O:derives G (entry p d n t l g h)) (I:derives G (input p d n t l k j m x u)):
 derives G (op p k t l m u g h).
Proof. eapply (ArithmeticStampCopyMotive.use G p d n t l g h k j m x u);[eapply (ArithmeticRankedOccurrenceInduction.run G ArithmeticStampCopyMotive.motive p);[exact M|intros K f b;exact (local K (ren f p) (ArithmeticRankedSubstitutionFrame.lift G p K f b R) (ArithmeticStampCopyStorage.lift G p K f b C))|exact O]|exact I]. Qed.
End ArithmeticStampCopySubstitution.
Print Assumptions ArithmeticStampCopySubstitution.substitute.
