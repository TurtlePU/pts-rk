(** Read the induction result attached to a physical child of the original
    rule. The proof-list bound belongs to the children list, so compose it
    with the bound of that list in its parent before selecting a stage. *)
From Stdlib Require Import List.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require OccurrenceRows PriorOccurrence StagePacket.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticSourcePremiseInduction ArithmeticTypedSourceApplicationRules
 ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits ArithmeticSourceModelWitnesses ArithmeticCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.

Lemma packet_ren e z n x y f : rename_formula f (OccurrenceRows.packet e z n x y) =
 OccurrenceRows.packet (act f e) (rn f z) (rn f n) (rn f x) (rn f y).
Proof.
 rewrite <- ArithmeticDomainSyntax.variables_substitution, OccurrenceRows.packet_sub,
  !ArithmeticSubstitutionComposition.term_variables.
 apply Occurrence.packet_ext; intros i; unfold sites, act, RoundLogic.mapped;rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity.
Qed.

Theorem read G e cs c d D x y A n z (F : derives G (PriorOccurrence.frame e))
 (cs_le : derives G (Le cs c)) (root : derives G (Le c (e 8)))
 (num : derives G (fact (e 1) (Succ (e 0)) Natural [d;n]))
 (mark : derives G (ArithmeticBoundedDigits.digitF (e 14)(e 13) (SourceSlots.source (e 15)(e 10)c) z))
 (child : derives G (ArithmeticSourcePremiseInduction.child schema e cs (ej d D x y A))) :
 derives G (OccurrenceRows.packet e z n x y).
Proof.
 eapply ex_elim; [exact child|].
 match goal with |-derives (?A::?C) _ => set (J:=A::C); pose (m:=ArithmeticSourceModelWitnesses.under_binder G A);
   pose (row:=and_right _ _ _ (here C A)) end.
 pose (strict:=and_left _ _ _ row); pose (tree:=and_left _ _ _ (and_right _ _ _ row)).
 pose proof (and_right _ _ _ (and_right _ _ _ row)) as ih.
 fold J in tree,ih. unfold shift_term in tree,ih; rewrite ArithmeticTypedSourceApplicationRules.ej_rename in tree,ih.
 rewrite Occurrence.at_occurrence in ih.
 pose proof (m _ F) as frame; rewrite PriorOccurrence.frame_ren in frame.
 pose proof (m _ mark) as mark'; rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,PriorOccurrence.pos_ren in mark'.
 pose proof (m _ num) as num'; rewrite fact_rename in num'.
 unfold shift_formula; rewrite packet_ren.
 pose (top := transitive _ _ _ _ strict (m _ cs_le)).
 eapply PriorOccurrence.premise; [exact frame|exact top| | |exact mark'|exact tree|exact num'|exact ih].
 - exact (successor_right _ _ _ (m _ root)).
 - exact (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ top) (m _ root)).
Qed.
Print Assumptions read.
