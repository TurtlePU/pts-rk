(** Every working hypothesis of hereditary guard transport follows from
    the original two stamped terms, the fresh lexical tables, and the
    original raw substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticModelCarrier ArithmeticOffsetShiftProgram ArithmeticOffsetShiftBridge ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionSetup ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionOffset ArithmeticRankedSubstitutionSupply ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGuardedStampProgram ArithmeticStampCopyProgram ArithmeticStampCopySupply ArithmeticStampCopyLexicalWorkspace ArithmeticStampCopyLexicalStorage ArithmeticStampCopyLexicalSyntax ArithmeticStampCopyGuardedSource ArithmeticStampCopyGuarded.
Module ArithmeticStampCopyGuardedSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticStampCopyGuardedSource.ArithmeticStampCopyGuardedSource.
Local Abbreviation rn:=rename_term.
Local Abbreviation fam:=ArithmeticRankedSubstitutionSupply.source.
Local Abbreviation cfg:=ArithmeticStampCopyLexicalWorkspace.config.
Local Abbreviation cd:=ArithmeticOffsetShiftCoherenceSetup.conditions.
Local Abbreviation pair:=ArithmeticStampCopyLexicalWorkspace.pair.
Local Abbreviation graph:=ArithmeticStampCopySupply.copy_graph.
Local Abbreviation table:=ArithmeticStampCopyLexicalStorage.tables.
Local Abbreviation oldbound:=ArithmeticOffsetSubstitutionSetup.source_bound.
Local Abbreviation oldraw:=ArithmeticOffsetSubstitutionSetup.source_table.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let h:=fresh in pose proof (and_right _ _ _ H) as h;get h].
Definition setup_in G s o P B S0 C R O E Q H (F:fam G s P) (SF:derives G (scoped s B S0)) (A:derives G (origins s o)) (MC:derives G (graph s C))
 (CO:derives G (cd (cfg (common_at s B) R O E))) (S:derives G (pair (common_at s B) R (size_at s B) Q H)):table G (cells_at s o B C R O Q H).
Proof.
 pose proof (and_left _ _ _ SF) as RS;pose proof (and_left _ _ _ (and_right _ _ _ SF)) as room;pose proof (and_right _ _ _ (and_right _ _ _ SF)) as sc;destruct F as [fa rm0 sc0 ma ar ac lam mb br bc orig chk source0 mr op mq ds];pose proof (and_left _ _ _ A) as bo;pose proof (and_right _ _ _ A) as ao.
 constructor.
 - exact mb.
 - exact ma.
 - exact ar.
 - get ao.
 - exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ CO).
 - exact (ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ CO).
 - get bo.
 - get bo.
 - get bo.
 - get ao.
 - get ao.
 - get ao.
 - exact mr.
 - exact MC.
 - eapply and_left;exact S.
 - eapply and_right;exact S.
 - apply reflexive.
 - intros K f mv j x y J off edge;pose proof (mv _ CO) as co;rewrite ArithmeticStampCopyLexicalWorkspace.cd_ren in co;pose proof (mv _ RS) as ff;rewrite ArithmeticCheckerFacts.model_rename in ff;pose proof (mv _ sc) as sco;rewrite ArithmeticCheckerFacts.fact_rename in sco.
   pose (w:=rn f (common_at s B));pose (fresh:=cfg w (rn f R) (rn f O) (rn f E)).
   eapply (ArithmeticRankedSubstitutionOffset.common K fresh (rn f B) (rn f S0) w (rn f R) (rn f (s 26)) (rn f (s 17)) j x y co ff);[|exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ co)| |exact sco|exact off|exact edge].
   + unfold fresh,w,cfg;cbn [ArithmeticOffsetShiftCoherenceSetup.offset_bound];rewrite common_at_ren;apply ArithmeticDigitBounds.extend_left.
   + eapply transitive;[exact J|exact (mv _ room)].
Defined.
Definition initial G s o P B S0 C R O E Q H l (F:fam G s P) (SF:derives G (scoped s B S0))
 (CO:derives G (cd (cfg (common_at s B) R O E)))
 (CP:derives G (ArithmeticStampCopyProgram.copied C (ArithmeticStampCopySupply.copy_cap s) (s 11) (s 34) (s 30) (s 31) l)):
 derives G (ArithmeticStampCopyLexicalSyntax.core (cells_at s o B C R O Q H) (s 29) (s 30) (s 31) (s 34) Zero (s 17) (s 36) l).
Proof.
 pose proof (and_left _ _ _ SF) as RS;pose proof (and_right _ _ _ (and_right _ _ _ SF)) as sc;pose proof (ArithmeticRankedSubstitutionSupply.raw_model _ _ _ F) as mr;pose proof (ArithmeticRankedSubstitutionSupply.operation _ _ _ F) as op.
 apply and_intro;[apply zero|apply and_intro;[|apply and_intro;[|exact CP]]].
   - eapply (ArithmeticOffsetShiftBridge.zero_fact G (cfg (common_at s B) R O E) B S0 (s 26) Zero (s 17) CO RS);[apply ArithmeticDigitBounds.extend_left|apply zero|exact sc].
   - eapply (ArithmeticModelCarrier.original_fact G (s 13) (common_at s B) (s 14) R);[apply ArithmeticAdditionCancellation.extend_right|exact mr|exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ CO)|exact op].
Qed.
Theorem row_in G s o P B S0 C R O E Q H l (F:fam G s P) (SF:derives G (scoped s B S0)) (A:derives G (origins s o)) (MC:derives G (graph s C))
 (CO:derives G (cd (cfg (common_at s B) R O E))) (S:derives G (pair (common_at s B) R (size_at s B) Q H))
 (CP:derives G (ArithmeticStampCopyProgram.copied C (ArithmeticStampCopySupply.copy_cap s) (s 11) (s 34) (s 30) (s 31) l)):
 derives G (ArithmeticGuardedStampProgram.guarded H (size_at s B) (s 26) (s 36) l).
Proof.
 pose (p:=cells_at s o B C R O Q H);pose (T:=setup_in G s o P B S0 C R O E Q H F SF A MC CO S).
 pose proof (initial G s o P B S0 C R O E Q H l F SF CO CP) as core;pose proof (ArithmeticRankedSubstitutionSupply.body_stamp _ _ _ F) as br.
 assert (old:derives G (ArithmeticStampCopyLexicalStorage.sourceG p (s 29) (s 30) (s 31))) by (pose proof (and_left _ _ _ A) as g;get g).
 pose proof (ArithmeticStampCopyGuarded.preserve G p (s 28) (s 29) (s 30) (s 31) (s 32) (s 33) (s 34) Zero (s 17) (s 36) l T br core old) as guarded.
 eapply ArithmeticFactTransport.transport;[|exact guarded];repeat split;first [apply arithmetic,addition_zero|apply eq_reflexivity|exact tt].
Qed.
Definition from_family G s P (F:fam G s P):derives G (scoped s (oldbound P) (oldraw P)).
Proof. apply and_intro;[exact (ArithmeticOffsetSubstitutionSetup.source_model G P (ArithmeticRankedSubstitutionSupply.family _ _ _ F))|apply and_intro;[exact (ArithmeticRankedSubstitutionSupply.source_room _ _ _ F)|exact (ArithmeticRankedSubstitutionSupply.scope_argument _ _ _ F)]]. Defined.
Theorem row G s o P C R O E Q H l (F:fam G s P) (A:derives G (origins s o)) (MC:derives G (graph s C))
 (CO:derives G (cd (cfg (common s P) R O E))) (S:derives G (pair (common s P) R (size s P) Q H))
 (CP:derives G (ArithmeticStampCopyProgram.copied C (ArithmeticStampCopySupply.copy_cap s) (s 11) (s 34) (s 30) (s 31) l)):
 derives G (ArithmeticGuardedStampProgram.guarded H (size s P) (s 26) (s 36) l).
Proof. exact (row_in G s o P (oldbound P) (oldraw P) C R O E Q H l F (from_family G s P F) A MC CO S CP). Qed.
End ArithmeticStampCopyGuardedSetup.
Print Assumptions ArithmeticStampCopyGuardedSetup.row.
