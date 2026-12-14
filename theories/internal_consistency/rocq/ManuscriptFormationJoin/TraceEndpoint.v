(** Interface between source typing and the public doubled-cut formula.
    The original trace supplies the checker, fixed source tagger and tower.
    Source typing writes one certificate in the allocated six and label tables. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationJoin Require SelectedRoot.
From ManuscriptMeasuredBottom Require Tagged.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptSourceExit Require RootRows.
From ManuscriptRoundPropagation Require Supply Actions.
From ManuscriptPositiveRouting Require Accepted HitTyping RoundBudget.
From ManuscriptPassSize Require PhaseDigit SourcePhases SourceSlots.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptProbeEntry Require ProbeApplication.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews HeadFacts.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage TagInductionRules.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticCutCheckerTrace
 ArithmeticDoubleTowerDomain ArithmeticDomainSyntax ArithmeticPredicateAbsoluteness ArithmeticCheckerArithmetization
 ArithmeticCallSyntax ArithmeticSourceModelWitnesses ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits ArithmeticAdditionCancellation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation raw z R := (model z R (Succ z)).
Local Abbreviation step := (HitTyping.service (RoundBudget.funding Var)).
Local Abbreviation empty := HeadFacts.empty.

Definition evidence (a : nat -> term) tags z H K := ArithmeticBoundedQuantifierBlocks.exists_block 3 z
 (And (TagPackets.ready_formula (up 3 (a 0)) (up 3 tags) (up 3 (a 8)) (Var 2) (Var 1))
 (CertificateLabels.paired (up 3 z) (up 3 K) (up 3 z) (up 3 H) Zero empty empty
  (Var 0) (Var 2) (Var 1) ProbeApplication.bottom (Succ Zero))).

Definition elaborates := forall G a tags z R H K,
 derives G (TraceEntry.entry a) -> derives G (TraceEntry.comparison_room a) -> derives G (RootRows.mark a z) -> derives G (Tagged.pair a tags) ->
 derives G (raw z R) -> derives G (TypingProgram.model z R (Succ z) H) -> derives G (CertificateLabels.model z K) ->
 derives G (evidence a tags z H K).

Theorem at_models G a tags z R H K B (preserve : Actions.preserve_positive) (hit : step)
 (entry : derives G (TraceEntry.entry a)) (stage : derives G (RootRows.mark a z))
 (tagger : derives G (SubjectTags.model (Storage.ceiling (a 0)) tags))
 (original : derives G (raw z R)) (six : derives G (TypingProgram.model z R (Succ z) H))
 (labels : derives G (CertificateLabels.model z K)) (cap : derives G (DegreeCaps.table z z R B))
 (result : derives G (evidence a tags z H K)) : derives G Bot.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact result].
 match goal with |- derives (?F :: ?C) _ => pose (m := ArithmeticSourceModelWitnesses.under_block 3 G z F);
    pose (data := here C F) end.
 pose proof (m _ entry) as src; rewrite TraceEntry.entry_ren in src.
 pose proof (m _ stage) as paid; rewrite RootRows.mark_ren in paid.
 pose proof (m _ tagger) as tag; rewrite TagInductionRules.model_ren in tag.
 pose proof (m _ original) as orig; rewrite model_rename in orig.
 pose proof (m _ six) as sm; rewrite TypingViews.model_ren in sm.
 pose proof (m _ labels) as lm; rewrite (Supply.real_ren Supply.labels z Zero Zero K) in lm.
 pose proof (m _ cap) as cm; rewrite (Supply.real_ren Supply.caps z z R B) in cm.
 pose (t := fun i => nth i [up 3 z;up 3 R;up 3 z;up 3 H;up 3 z;up 3 K;Var 0;Var 2;Var 1] Zero).
 eapply (SelectedRoot.at_tables _ _ _ _ t (up 3 R) (up 3 B) preserve (Accepted.lower hit) src paid tag); [|exact orig|exact cm].
 unfold SelectedRoot.typed.
 repeat first [exact orig|exact sm|exact lm|exact data|apply reflexive|apply and_intro].
Qed.

Local Definition kinds i := match i with 0 => Supply.typing | 1 => Supply.labels | _ => Supply.caps end.

Theorem at_digit (source : elaborates) (preserve : Actions.preserve_positive) (hit : step)
 G a z (entry : derives G (TraceEntry.entry a)) (space : derives G (TraceEntry.comparison_room a)) (stage : derives G (RootRows.mark a z)) : derives G Bot.
Proof.
 eapply (Supply.open_one Supply.raw G z Zero Zero); intros J f m R _ raw0.
 eapply (Supply.collect 3 J kinds (fun _ => rn f z) (rn f z) R); intros I g u tabs chosen.
 pose (k := fun i => g (f i)). pose (v := Supply.join _ _ _ _ _ m u).
 pose proof (v _ entry) as src; rewrite TraceEntry.entry_ren in src.
 pose proof (v _ space) as comp; rewrite TraceEntry.comparison_room_ren in comp.
 pose proof (v _ stage) as paid; rewrite RootRows.mark_ren in paid.
 change (derives J (raw (rn f z) R)) in raw0. pose proof (u _ raw0) as orig.
 rewrite model_rename in orig. change (derives I (raw (rn g (rn f z)) (rn g R))) in orig.
 rewrite ArithmeticEquality.rename_term_comp in orig.
 pose proof (snd (chosen 0 ltac:(lia))) as sm. pose proof (snd (chosen 1 ltac:(lia))) as lm.
 pose proof (snd (chosen 2 ltac:(lia))) as cm.
 change (derives I (TypingProgram.model (rn g (rn f z)) (rn g R) (Succ (rn g (rn f z))) (tabs 0))) in sm.
 change (derives I (CertificateLabels.model (rn g (rn f z)) (tabs 1))) in lm.
 change (derives I (DegreeCaps.table (rn g (rn f z)) (rn g (rn f z)) (rn g R) (tabs 2))) in cm.
 rewrite !ArithmeticEquality.rename_term_comp in sm,lm,cm.
 eapply (Tagged.from_entry I (act k a) _ src); intros L j tags w _ picked.
 pose proof (w _ src) as root; rewrite TraceEntry.entry_ren in root.
 pose proof (w _ comp) as room; rewrite TraceEntry.comparison_room_ren in room.
 pose proof (w _ paid) as loc; rewrite RootRows.mark_ren in loc.
 pose proof (w _ orig) as raw1; rewrite model_rename in raw1.
 pose proof (w _ sm) as six; rewrite TypingViews.model_ren in six.
 pose proof (w _ lm) as labels; rewrite (Supply.real_ren Supply.labels (rn k z) Zero Zero (tabs 1)) in labels.
 pose proof (w _ cm) as caps; rewrite (Supply.real_ren Supply.caps (rn k z) (rn k z) (rn g R) (tabs 2)) in caps.
 eapply (at_models _ _ _ _ _ _ _ _ preserve hit root loc (and_left _ _ _ picked) raw1 six labels caps).
 exact (source _ _ _ _ _ _ _ root room loc picked raw1 six labels).
Qed.

Theorem from_matrix (source : elaborates) (preserve : Actions.preserve_positive) (hit : step) G
 (cut : derives G (ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0))
 (trace : derives G (embed ArithmeticCheckerArithmetization.A)) : derives G Bot.
Proof.
 eapply (TraceEntry.from_matrix_funded G Bot cut trace); intros J f a m _ _ space entry.
 pose (frame := and_left _ _ _ entry).
 pose (sg := Resources.tower _ _ (and_left _ _ _ (and_right _ _ _ entry))).
 eapply (ArithmeticSourceModelWitnesses.with_digit J _ _ _ _ _ Bot sg
    (PhaseDigit.open_fits _ _ _ _ _ _ _ _ _ _ _ _ _ frame)).
 intros I g z u _ mark. pose proof (u _ entry) as src; rewrite TraceEntry.entry_ren in src.
 pose proof (u _ space) as room; rewrite TraceEntry.comparison_room_ren in room.
 eapply (at_digit source preserve hit I (act g a) z src room).
 change (derives I (ArithmeticBoundedDigits.digitF (rn g (a 14)) (rn g (a 13))
    (rn g (SourcePhases.open_base (a 15) (a 10) (a 8))) z)) in mark.
 unfold RootRows.mark,SourcePhases.open_base,SourcePhases.typing,SourcePhases.typing_base,
   SourcePhases.comparison,SourcePhases.compare_base,SourcePhases.twice in mark |- *.
 cbn [rename_term] in mark; rewrite PriorOccurrence.pos_ren in mark.
 unfold SourceSlots.block in mark; cbn [rename_term] in mark; rewrite ArithmeticCallSyntax.numeral_rename in mark; exact mark.
Qed.

Theorem from_elaboration (source : elaborates) (preserve : Actions.preserve_positive) (hit : step) :
 derives [] ArithmeticCutCheckerTrace.consistency.
Proof.
 rewrite ArithmeticCutCheckerTrace.consistency_shape; apply all_intro,imp_intro,all_intro,imp_intro,imp_intro.
 eapply (from_matrix source preserve hit); [apply under,here|].
 eapply backward; [eapply ArithmeticCutCheckerTrace.matrix_equivalence; [apply under,here|]|apply here].
 apply assumption; cbn [In map]; right;right;left; unfold shift_formula; rewrite ArithmeticDomainSyntax.at_rename;reflexivity.
Qed.
Print Assumptions at_models.
Print Assumptions at_digit.
Print Assumptions from_matrix.
Print Assumptions from_elaboration.
