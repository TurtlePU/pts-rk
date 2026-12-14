(** Select the subject and its canonical classifier in one physical tagger.
    The source comparison can retain this table through all of its calls. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredBottom Require Canonical.
From ManuscriptBottomFormation Require Original Classifier.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptFormationHeight Require Depth.
From ManuscriptUntaggedEquality Require Midpoint.
From ManuscriptUntaggedErasure Require Window.
From ManuscriptArithmeticDecoration Require Storage TagInduction TagPackets SubjectTags.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptObservationCost Require Payment.
From ManuscriptProbeEntry Require ProbeApplication.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticFiniteSetActions
 ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticTypedSourceTreeViews ArithmeticTreeCodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rn := rename_term.
Local Abbreviation cap W := (ArithmeticFiniteSetActions.capacity (Succ (Storage.ceiling W))).

Local Lemma fee G q : derives G (Le (Workspace.price q) (Midpoint.fee q)).
Proof.
 apply ArithmeticTermTowerBounds.monotone.
 eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|].
 apply ArithmeticTermTowerBounds.increasing.
Qed.

Lemma tag_cost G q : derives G (Le (cap q) (Midpoint.fee q)).
Proof.
 pose proof (ArithmeticTermTowerBounds.expression_bound (cap (Var 0)) G (fun _ => q) q
   (fun _ => reflexive G q)) as cost.
 eapply transitive; [exact cost|].
 eapply transitive with (t := Workspace.price q).
 - apply ArithmeticTermTowerBounds.height_monotone; vm_compute; lia.
 - apply fee.
Qed.

Definition pair a tags :=
 And (SubjectTags.model (Storage.ceiling (a 0)) tags)
 (And (TagPackets.packet (a 0) tags (a 8))
 (And (Classifier.formed (a 0) (a 1) tags)
 (And (Depth.tree (a 18) (a 19) Original.proof (numeral 4)) (Le (numeral 4) (a 8))))).

(** The five arguments requested when specializing the source typing
    induction at its canonical classifier. *)
Definition arguments i := nth i [ArithmeticCheckerProgram.nc 1; Original.proof;
 ProbeApplication.bottom; SubjectTags.zero_sort; Succ Zero] Zero.

Theorem fits G a tags (source : derives G (TraceEntry.entry a)) (selected : derives G (pair a tags)) :
 forall i, derives G (Le (arguments i) (a 17)).
Proof.
 pose (env := and_left _ _ _ (and_right _ _ _ source)).
 pose (fixed := Resources.fixed _ a env).
 pose (space := and_right _ _ _ (and_right _ _ _ fixed)).
 pose (first := and_left _ _ _ space).
 pose (last := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ space))).
 pose (floor := transitive _ _ _ _ (fee G (a 0)) (transitive _ _ _ _ first last)).
 pose (rw := transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G (a 0)) floor).
 assert (tw : derives G (Le (Storage.ceiling (a 0)) (a 17))).
 { eapply transitive; [|exact floor].
   pose proof (ArithmeticTermTowerBounds.expression_bound (Storage.ceiling (Var 0)) G (fun _ => a 0)
     (a 0) (fun _ => reflexive G (a 0))) as w.
   rewrite TagPackets.ceiling_sub in w. eapply transitive; [exact w|].
   apply ArithmeticTermTowerBounds.height_monotone; vm_compute; lia. }
 pose (formation := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ selected))).
 pose (tree := and_left _ _ _ formation).
 pose (natural := and_left _ _ _ (and_right _ _ _ formation)).
 pose (label := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ formation))).
 intros [|[|[|[|[|i]]]]].
 - exact (transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 natural) rw).
 - exact (transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 tree) rw).
 - exact (transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 label) tw).
 - exact (transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 label) tw).
 - exact (transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 natural) rw).
 - destruct i; apply zero.
Qed.

Theorem from_entry G a Z (source : derives G (TraceEntry.entry a))
 (use : forall J f tags, mv G J f -> derives J (Le tags (rn f (a 17))) ->
   derives J (pair (act f a) tags) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply ex_elim; [exact (SubjectTags.build_table G (Storage.ceiling (a 0)))|].
 match goal with |- derives (?F :: ?C) _ =>
   pose (m := ArithmeticSourceModelWitnesses.under_binder G F);
   pose proof (and_left _ _ _ (here C F)) as bound;
   pose proof (and_right _ _ _ (here C F)) as tagger end.
 pose proof (m _ source) as entry; rewrite TraceEntry.entry_ren in entry.
 pose (e := act S a).
 unfold shift_term in tagger; rewrite TagPackets.ceiling_ren in tagger.
 pose (env := and_left _ _ _ (and_right _ _ _ entry)).
 pose (raw := Resources.original _ e env).
 pose (point := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ entry)))).
 pose (root := and_right _ _ _ point).
 pose (subject := TagInduction.typing _ _ _ _ _ _ _ _ _ raw tagger root).
 pose (fixed := Resources.fixed _ e env).
 pose (space := and_right _ _ _ (and_right _ _ _ fixed)).
 pose (first := and_left _ _ _ space).
 pose (last := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ space))).
 match type of bound with derives ?J _ =>
   change (derives J (Le (Var 0) (ArithmeticFiniteSetActions.capacity (Succ (rn S (Storage.ceiling (a 0))))))) in bound end.
 rewrite TagPackets.ceiling_ren in bound.
 apply (use _ S (Var 0) m).
 - exact (transitive _ _ _ _ bound (transitive _ _ _ _ (tag_cost _ (e 0)) (transitive _ _ _ _ first last))).
 - apply and_intro; [exact tagger|]. apply and_intro; [exact subject|].
   exact (Canonical.from_entry _ e (Var 0) entry tagger).
Qed.
Print Assumptions from_entry.
Print Assumptions fits.
