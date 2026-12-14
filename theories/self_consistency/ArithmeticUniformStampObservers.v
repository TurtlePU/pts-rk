(** Fixed observers for an entire ranked history. A single stamp can be
    collected, with the same flag, rank, hereditary bound and lexical
    guards, independently of the old graphs and current pass number. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedLabelCeiling ArithmeticRankedUniformObserver ArithmeticStampCeilingCompaction ArithmeticStampGuardCompaction ArithmeticStampCopyGuardedSource ArithmeticGuardedStampProgram ArithmeticSelectedStampProgram ArithmeticStampCopyLexicalWorkspace ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftCoherenceSetup ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformStampObservers.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation rank:=ArithmeticRankedRedexProgram.model.
Local Abbreviation act:=ArithmeticRankedLabelCeiling.actual.
Local Abbreviation ceil:=ArithmeticRankedLabelCeiling.model.
Local Abbreviation guard:=ArithmeticGuardedStampProgram.guarded.
Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation origin:=ArithmeticStampCopyGuardedSource.origin.
Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit.
Local Abbreviation cd:=ArithmeticOffsetShiftCoherenceSetup.conditions.
Local Abbreviation cfg:=ArithmeticStampCopyLexicalWorkspace.config.
Local Abbreviation pair:=ArithmeticStampCopyLexicalWorkspace.pair.
Definition rank_size (p:fs):=ArithmeticRankedUniformObserver.size (p 0) (p 1) (p 2).
Definition ceiling_size (p:fs):=ArithmeticStampCeilingCompaction.size (p 0) (rank_size p).
Definition guard_size (p:fs):=ArithmeticStampGuardCompaction.size (rank_size p) (p 1).
Definition slots (B W top U Z C R O E Q H:term) (i:nat):=match i with 0=>B|1=>W|2=>top|3=>U|4=>Z|5=>C|6=>R|7=>O|8=>E|9=>Q|_=>H end.
Definition models (p:fs):=And (raw (p 1) (p 3) (Succ(p 1))) (And (rank (rank_size p) (p 3) (Succ(p 1)) (p 4)) (And (ceil (ceiling_size p) (p 5))
 (And (cd (cfg (limit(p 1)) (p 6) (p 7) (p 8))) (pair (limit(p 1)) (p 6) (guard_size p) (p 9) (p 10))))).
Definition row (p:fs) d n t l g h:=And (mark (p 4) (rank_size p) d n t l g h) (And (act (p 5) (ceiling_size p) (p 0) t l) (guard (p 10) (guard_size p) n t l)).
Lemma rank_ren p f:rn f (rank_size p)=rank_size (ren f p).
Proof. unfold rank_size;rewrite ArithmeticRankedUniformObserver.size_rename;reflexivity. Qed.
Lemma ceil_ren p f:rn f (ceiling_size p)=ceiling_size (ren f p).
Proof. unfold ceiling_size;rewrite ArithmeticStampCeilingCompaction.size_ren,rank_ren;reflexivity. Qed.
Lemma guard_ren p f:rn f (guard_size p)=guard_size (ren f p).
Proof. unfold guard_size;rewrite ArithmeticStampGuardCompaction.size_ren,rank_ren;reflexivity. Qed.
Lemma models_ren p f:rename_formula f (models p)=models (ren f p).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticRankedRedexProgram.model_rename,ArithmeticRankedLabelCeiling.model_rename,ArithmeticStampCopyLexicalWorkspace.cd_ren,ArithmeticStampCopyLexicalWorkspace.pair_ren,rank_ren,ceil_ren,guard_ren,ArithmeticOffsetShiftEnvelopes.limit_rename;reflexivity. Qed.
Lemma row_ren p d n t l g h f:rename_formula f (row p d n t l g h)=row (ren f p) (rn f d) (rn f n) (rn f t) (rn f l) (rn f g) (rn f h).
Proof. unfold row;cbn [rename_formula];rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticRankedLabelCeiling.actual_rename,ArithmeticGuardedStampProgram.guarded_rename,rank_ren,ceil_ren,guard_ren;reflexivity. Qed.
Lemma row_bounded p d n t l g h:bounded (row p d n t l g h).
Proof. unfold row;apply bounded_and;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and;apply ArithmeticCheckerFacts.fact_bounded]. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Theorem collect G p V Z D m A U S Q W R H d n t l g h (T:derives G (models p))
 (M:derives G (rank V D m Z)) (K:derives G (mark Z V d n t l g h)) (U0:derives G (ceil A U)) (U1:derives G (act U A (p 0) t l))
 (D0:derives G (origin S Q W R H n t l)) (SC:derives G (ArithmeticCheckerFacts.fact (p 3) (Succ(p 1)) Scope [n;t])) (paid:derives G (Le d (p 2))):derives G (row p d n t l g h).
Proof.
 assert (rm:derives G (rank (rank_size p) (p 3) (Succ(p 1)) (p 4))) by get T.
 assert (k:derives G (mark (p 4) (rank_size p) d n t l g h)).
 { eapply (ArithmeticRankedUniformObserver.collect_at G V Z D m A U (p 0) (p 1) (p 3) d (p 2));[exact M|exact K|exact U0|exact U1|get T|exact SC|exact paid|exact rm]. }
 apply and_intro;[exact k|apply and_intro].
 - eapply (ArithmeticStampCeilingCompaction.compact G (rank_size p) (p 4) (p 3) (Succ(p 1)) (p 0) A U (ceiling_size p) (p 5) d n t l g h);[exact rm|exact k|exact U0|exact U1|get T|apply reflexive].
 - assert (v:derives G (origin (guard_size p) (p 9) (limit(p 1)) (p 6) (p 10) n t l)).
   { eapply (ArithmeticStampGuardCompaction.guarded G (rank_size p) (p 4) (p 3) (Succ(p 1)) (p 1) (p 3) (p 6) (p 7) (p 8) (p 9) (p 10) S Q W R H d n t l g h);[exact rm|exact k|get T|exact SC|get T|get T|exact D0]. }
   get v.
Qed.
Theorem select G p S Q W R H d n t l g h i v (T:derives G (models p)) (RK:derives G (row p d n t l g h))
 (O:derives G (ArithmeticStampGuardCompaction.old S Q W R H)) (C:derives G (sel Q S n i t l v))
 (SC:derives G (ArithmeticCheckerFacts.fact (p 3) (Succ(p 1)) Scope [n;t])) (I:derives G (Le i n)) (V:derives G (Le v (rank_size p))):derives G (sel (p 9) (guard_size p) n i t l v).
Proof. eapply (ArithmeticStampGuardCompaction.selected G (rank_size p) (p 4) (p 3) (Succ(p 1)) (p 1) (p 3) (p 6) (p 7) (p 8) (p 9) (p 10) S Q W R H d n t l g h i v);first [get T|get RK|exact O|exact C|exact SC|exact I|exact V]. Qed.
End ArithmeticUniformStampObservers.
Print Assumptions ArithmeticUniformStampObservers.collect.
Print Assumptions ArithmeticUniformStampObservers.select.
