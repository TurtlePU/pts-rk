(** Retrieve a genuine equality premise from its own earlier source
    digit and widen its packet to the parent constructor's input digit. *)
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require OccurrenceRows SourceDigit StagePacket StagePrices.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptPassSize Require SourceSlots TraceWindow RankWindow.
From ManuscriptSourceCoherence Require SubstituteState.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowBudget ArithmeticSourceModelWitnesses ArithmeticTowerRowSyntax
 ArithmeticWorkerBodyEnvironment ArithmeticAdditionCancellation ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits
 ArithmeticCallSyntax ArithmeticTypedSourceApplicationRules ArithmeticFiniteChoiceConstruction ArithmeticDomainSyntax ArithmeticTypedSourceTreeViews ArithmeticTermTowerBounds ArithmeticSourcePremiseInduction.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Local Abbreviation pos := SourceSlots.source.
Definition frame (e : nat->term) := RankWindow.input (e 0)(e 1)(e 7)(e 8)(e 9)(e 10)
 (e 11)(e 12)(e 13)(e 14)(e 15)(e 16).
Lemma frame_ren e f : rename_formula f (frame e) = frame (act f e).
Proof. unfold frame, RankWindow.input. cbn [rename_formula].
 rewrite model_rename,ArithmeticTypedSourceTreeViews.root_point_rename,RankWindow.fields_ren;reflexivity. Qed.
Lemma pos_ren start l i f : rn f (pos start l i) = pos (rn f start) (rn f l) (rn f i).
Proof. unfold SourceSlots.source, SourceSlots.block, TraceWindow.source_levels.
 cbn [rename_term]; rewrite !ArithmeticCallSyntax.numeral_rename; reflexivity. Qed.

Lemma widen G e z v n x y (D : derives G (StagePacket.packet e z n x y)) (le : derives G (Le z v)) :
 derives G (StagePacket.packet e v n x y).
Proof.
 eapply StagePacket.take; [exact D|]; intros J f m a fits state; rewrite StagePacket.packet_ren.
 apply (StagePacket.put _ _ a); [intros j hj; exact (transitive _ _ _ _ (fits j hj) (m _ le))|exact state].
Qed.

Lemma inside G e i (F : derives G (frame e)) (within : derives G (Le i (Succ (e 8)))) :
 derives G (Le (pos (e 15) (e 10) i) (e 11)).
Proof.
 pose (last := SourceSlots.fits G _ _ _ _ _ _ _ _ _ _ _ _ i Zero F within (zero _ _)).
 eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|exact last].
Qed.

Theorem premise G e i child d D x y A n z
 (F : derives G (frame e)) (prior : derives G (Le (Succ child) i)) (current : derives G (Le i (Succ (e 8))))
 (root : derives G (Le child (e 8)))
 (mark : derives G (digit (e 14)(e 13)(pos (e 15)(e 10)i) z))
 (subtree : derives G (ArithmeticSourcePremiseInduction.source e child (ej d D x y A)))
 (num : derives G (fact (e 1) (Succ (e 0)) Natural (d::n::nil)))
 (ih : derives G (Occurrence.task e child (ej d D x y A))) :
 derives G (StagePacket.packet (sites e) z n x y).
Proof.
 pose (segment := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F))).
 pose (last := inside _ _ _ F current).
 pose (order := SourceDigit.monotone G (e 15)(e 10) _ _ prior).
 eapply (ArithmeticSourceModelWitnesses.with_digit G (e 11)(e 12)(e 13)(e 14)(position e child));
 [exact segment|exact (transitive _ _ _ _ order last)|].
 intros J f v m paid selected. rewrite StagePacket.packet_ren.
 pose proof (m _ ih) as I.
 rewrite <- Occurrence.at_occurrence, ArithmeticSourcePremiseInduction.result_rename, Occurrence.at_occurrence in I.
 pose proof (m _ subtree) as tree; rewrite ArithmeticSourcePremiseInduction.source_rename in tree.
 pose proof (m _ num) as nc; rewrite fact_rename in nc.
 pose proof (m _ mark) as endpoint; rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in endpoint.
 pose proof (m _ segment) as sg; rewrite ArithmeticTowerRowSyntax.segment_rename in sg.
 pose proof (ArithmeticWorkerBodyEnvironment.digit_order _ _ _ _ _ _ _ _ _ sg (m _ order) (m _ last) selected endpoint) as bound.
 eapply widen; [|exact bound].
 unfold position in selected. rewrite pos_ren in selected.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename in I,tree.
 pose (P := OccurrenceRows.read _ _ _ _ _ _ _ _ _ _ I tree nc (m _ root) paid selected).
 eapply ArithmeticFiniteChoiceConstruction.same_formula; [exact P|]. apply Occurrence.packet_ext.
 intros j; destruct j as [|[|[|[|[|[|j]]]]]]; unfold sites,act,RoundLogic.mapped; cbn [List.nth];
 first [reflexivity|symmetry; apply SubstituteState.width_ren|destruct j; reflexivity].
Qed.
