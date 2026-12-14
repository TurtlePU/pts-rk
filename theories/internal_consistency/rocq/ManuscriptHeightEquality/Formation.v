(** Use the actual digit at the end of source formation as the width of the
    original checker. Read the original accepted root at this width and build
    its height row in the same depth table used for generated occurrences. *)
From Stdlib Require Import List Lia.
From ManuscriptHeightEquality Require Resources Setup.
From ManuscriptFormationHeight Require Depth Original.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require PriorOccurrence SourceSeed SourceDigit.
From ManuscriptPassSize Require SourceSlots TraceWindow.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalModelExistence ArithmeticModelCarrier
 ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticSourceModelWitnesses
 ArithmeticDomainSyntax ArithmeticTowerRowSyntax ArithmeticBoundedDigitSubstitution ArithmeticBoundedDigits
 ArithmeticWorkerBodyEnvironment ArithmeticAdditionCancellation ArithmeticCallSyntax ArithmeticFiniteSetActions
 ArithmeticCutTreeBudget ArithmeticTowerFixedIteration ArithmeticSourceWindowBudget ArithmeticNumeralDeductions
 ArithmeticAdditionOrder ArithmeticMultiplicationOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation cap W := (ArithmeticFiniteSetActions.capacity (Succ W)).
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Local Abbreviation claim := ArithmeticTypedSourceTreeViews.bottom_claim.
Definition stop (e : nat -> term) := Add (e 15) (TraceWindow.source_levels (e 10)).
Definition checker (e : nat -> term) q R H i :=
 match i with 0 => q | 1 => R | 18 => Workspace.price q | 19 => H
 | 20 => e 0 | 21 => e 1 | _ => e i end.

Local Lemma at_models G q Z
 (use : forall J f R H, mv G J f ->
  derives J (Le R (cap (rn f q))) ->
  derives J (Le H (cap (Workspace.price (rn f q)))) ->
  derives J (raw (rn f q) R) ->
  derives J (Depth.model (Workspace.price (rn f q)) H) ->
  derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply ex_elim; [exact (ArithmeticOriginalModelExistence.exists_model G q (Succ q))|].
 match goal with |- derives (?D :: ?C) _ =>
   pose (m := ArithmeticSourceModelWitnesses.under_binder G D);
   pose (r := and_right _ _ _ (here C D)); pose (b := and_left _ _ _ (here C D)) end.
 eapply ex_elim; [apply (Depth.build _ (Workspace.price (rn S q)))|].
 match goal with |- derives (?D :: map shift_formula ?C) _ =>
   pose (u := ArithmeticSourceModelWitnesses.under_binder C D);
   pose proof (and_right _ _ _ (here (map shift_formula C) D)) as h;
   pose proof (and_left _ _ _ (here (map shift_formula C) D)) as a end.
 unfold shift_formula; rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (use _ (fun i => S (S i)) (rn S (Var 0)) (Var 0) (Supply.join _ _ _ _ _ m u)).
 - pose proof (u _ b) as bound.
   match type of bound with derives ?J _ => change (derives J (Le (rn S (Var 0)) (cap (rn S (rn S q))))) in bound end.
   rewrite ArithmeticEquality.rename_term_comp in bound; exact bound.
 - match type of a with derives ?J _ => change (derives J (Le (Var 0) (cap (rn S (Workspace.price (rn S q)))))) in a end.
   unfold Workspace.price in a |- *; rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticEquality.rename_term_comp in a; exact a.
 - pose proof (u _ r) as old; match type of old with derives ?J _ => change (derives J (rename_formula S (raw (rn S q) (Var 0)))) in old end.
   rewrite model_rename in old; cbn [rename_term] in old; rewrite ArithmeticEquality.rename_term_comp in old;exact old.
 - match type of h with derives ?J _ => change (derives J (Depth.model (rn S (Workspace.price (rn S q))) (Var 0))) in h end.
   unfold Workspace.price in h |- *; rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticEquality.rename_term_comp in h;exact h.
Qed.

Lemma stop_ren e f : rn f (stop e) = stop (act f e).
Proof. unfold stop, TraceWindow.source_levels; cbn [rename_term]; rewrite ArithmeticCallSyntax.numeral_rename; reflexivity. Qed.

Lemma original_width G e q (F : derives G (PriorOccurrence.frame e))
 (paid : derives G (digit (e 14) (e 13) (stop e) q)) : derives G (Le (e 0) q).
Proof.
 pose (fields := and_right _ _ _ (and_right _ _ _ F)).
 pose (point := and_right _ _ _ fields).
 eapply transitive; [exact (and_left _ _ _ (and_right _ _ _ point))|].
 eapply ArithmeticWorkerBodyEnvironment.digit_order; [exact (and_left _ _ _ fields)|
   apply ArithmeticAdditionCancellation.extend_right| |exact (and_left _ _ _ point)|exact paid].
 eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|].
 exact (PriorOccurrence.inside _ _ Zero F (zero _ _)).
Qed.

(** Each of the first m binary digits contributes 814 positions. Exposing
    m keeps numeral calculations small for callers that need few positions. *)
Theorem reserve G e q k m (height : k <= 814*m) (prefix : m <= 76)
 (F : derives G (PriorOccurrence.frame e)) (paid : derives G (digit (e 14) (e 13) (stop e) q)) :
 derives G (Le (ArithmeticTermTowerBounds.iterate k (e 16)) q).
Proof.
 pose (raw0 := and_left _ _ _ F).
 pose (point := and_left _ _ _ (and_right _ _ _ F)).
 pose (fields := and_right _ _ _ (and_right _ _ _ F)).
 pose (bits := ArithmeticCutTreeBudget.length_bound _ _ _ _ _ _ _ raw0 point).
 eapply (ArithmeticSourceWindowBudget.repeated k G (e 11) (e 12) (e 13) (e 14)
   (e 15) (stop e) _ _ (and_left _ _ _ fields)).
 - eapply left_equality; [apply ArithmeticEquality.symmetry,ArithmeticTowerFixedIteration.advance_add|].
   apply ArithmeticAdditionOrder.right_monotone.
   eapply transitive with (t := Mul (ArithmeticTreeCodes.numeral 814) (ArithmeticTreeCodes.numeral m)).
   + eapply right_equality; [apply ArithmeticEquality.symmetry,ArithmeticNumeralDeductions.multiply|].
     exact (ArithmeticNumeralDeductions.order (814*m) k height G).
   + apply ArithmeticMultiplicationOrder.right_monotone.
     exact (transitive _ _ _ _ (ArithmeticNumeralDeductions.order 76 m prefix G) bits).
 - eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|].
   exact (PriorOccurrence.inside _ _ Zero F (zero _ _)).
 - exact (and_left _ _ _ (and_right _ _ _ fields)).
 - exact paid.
Qed.

Definition rows e q R H :=
 And (raw q R) (And (Depth.model (Workspace.price q) H)
 (And (Le R (cap q)) (And (Le H (cap (Workspace.price q)))
 (And (fact R (Succ q) Tree [e 8;claim (e 9)])
      (Depth.tree (Workspace.price q) H (e 8) (e 8)))))).

Theorem receive G e q Z (F : derives G (PriorOccurrence.frame e))
 (paid : derives G (digit (e 14) (e 13) (stop e) q))
 (use : forall J f R H, mv G J f ->
  derives J (rows (act f e) (rn f q) R H) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
 pose (incl := original_width _ _ _ F paid).
 eapply (at_models G q); intros J f R H m rc hc raw0 depth.
 pose proof (m _ F) as frame; rewrite PriorOccurrence.frame_ren in frame.
 pose (e' := act f e).
 pose (root := and_right _ _ _ (and_left _ _ _ (and_right _ _ _ frame))).
 pose (tree := ArithmeticModelCarrier.original_fact J (e' 0) (rn f q) (e' 1) R Tree
   [e' 8;claim (e' 9)] (m _ incl) (and_left _ _ _ frame) raw0 root).
 apply (use J f R H m).
 apply and_intro; [exact raw0|]. apply and_intro; [exact depth|].
 apply and_intro; [exact rc|]. apply and_intro; [exact hc|].
 apply and_intro; [exact tree|].
 exact (Original.from_tree J _ _ _ _ _ _ raw0 depth (reflexive _ _) tree).
Qed.

Theorem prepare G e q R H Z (F : derives G (PriorOccurrence.frame e))
 (paid : derives G (digit (e 14) (e 13) (stop e) q)) (built : derives G (rows e q R H))
 (use : forall J f Tag S K z, mv G J f ->
  derives J (Resources.data (SourceSeed.params (act f (checker e q R H)) Tag S K z)) ->
  derives J (rename_formula f Z)) : derives G Z.
Proof.
 pose (raw0 := and_left _ _ _ built).
 pose (depth := and_left _ _ _ (and_right _ _ _ built)).
 eapply (Setup.prepare G (checker e q R H) (stop e) q Z raw0 depth).
 - exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F))).
 - exact (PriorOccurrence.inside _ _ _ F (reflexive _ _)).
 - apply ArithmeticAdditionCancellation.extend_right.
 - exact paid.
 - apply reflexive.
 - exact use.
Qed.
Print Assumptions receive.
Print Assumptions prepare.
Print Assumptions reserve.
