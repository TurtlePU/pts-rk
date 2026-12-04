(** At the root the selected classifier is known. Its physical formation has
    branch height four, irrespective of the incoming proof of Bottom. *)
From Stdlib Require Import List Lia.
From ManuscriptBottomFormation Require Original Classifier Budget.
From ManuscriptFormationHeight Require Construct Depth DepthView.
From ManuscriptHeightEquality Require Formation Resources TraceEntry.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptArithmeticDecoration Require RuleStorage SubjectTags Storage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticNumeralDeductions
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticEquality ArithmeticSourceRootReserve
 ArithmeticSourceWindowBudget ArithmeticTowerFixedIteration ArithmeticTermTowerBounds ArithmeticCutTreeBudget
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticMultiplicationOrder ArithmeticTypedSourceTreeViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation four := (numeral 4).

Lemma child G W j k args kids i (parent : derives G (Le (Original.node j k args kids) W)) :
 derives G (Le (nth i kids Zero) W).
Proof.
 eapply transitive; [apply RuleStorage.component|].
 exact (Construct.right_bound _ _ _ _ (Construct.right_bound _ _ _ _ parent)).
Qed.

Theorem height G W V H (M : derives G (Depth.model V H)) (room : derives G (Le (Workspace.price W) V))
 (fits : derives G (Le Original.proof W)) (limit : derives G (Le four W)) :
 derives G (Depth.tree V H Original.proof four).
Proof.
 pose proof (child _ _ _ _ _ _ 0 fits) as s.
 pose proof (child _ _ _ _ _ _ 1 fits) as v.
 change (derives G (Le Original.t1 W)) in s; change (derives G (Le Original.t3 W)) in v.
 pose (ctx := child _ _ _ _ _ _ 0 v); pose (nilctx := child _ _ _ _ _ _ 0 s).
 assert (budget : forall k, k<=4 -> derives G (Le (numeral k) W)) by
   (intros k hk; exact (transitive _ _ _ _ (ArithmeticNumeralDeductions.order 4 k hk G) limit)).
 assert (t0 : derives G (Depth.tree V H Original.t0 Zero)).
 { apply (Construct.node G V H _ _ [] Zero W M room (zero _ _) nilctx).
   intros [|i] p occurs; discriminate. }
 assert (t1 : derives G (Depth.tree V H Original.t1 (numeral 1))).
 { apply (Construct.node G V H _ _ [Original.t0] _ W M room (budget 1 ltac:(lia)) s).
   intros [|[|i]] p occurs; inversion occurs; subst; exact (DepthView.put _ _ _ _ _ _ (reflexive _ _) t0). }
 assert (t2 : derives G (Depth.tree V H Original.t2 (numeral 2))).
 { apply (Construct.node G V H _ _ [Original.t1] _ W M room (budget 2 ltac:(lia)) ctx).
   intros [|[|i]] p occurs; inversion occurs; subst; exact (DepthView.put _ _ _ _ _ _ (reflexive _ _) t1). }
 assert (t3 : derives G (Depth.tree V H Original.t3 (numeral 3))).
 { apply (Construct.node G V H _ _ [Original.t2] _ W M room (budget 3 ltac:(lia)) v).
   intros [|[|i]] p occurs; inversion occurs; subst; exact (DepthView.put _ _ _ _ _ _ (reflexive _ _) t2). }
 apply (Construct.node G V H _ _ [Original.t1;Original.t3] _ W M room limit fits).
 intros [|[|[|i]]] p occurs; inversion occurs; subst.
 - exact (DepthView.put _ _ _ _ _ _ (ArithmeticNumeralDeductions.order 4 2 ltac:(lia) G) t1).
 - exact (DepthView.put _ _ _ _ _ _ (reflexive _ _) t3).
Qed.

Lemma width G a (entry : derives G (TraceEntry.entry a)) : derives G (Le Original.width (a 0)).
Proof.
 pose (frame := and_left _ _ _ entry).
 pose (paid := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry))).
 eapply transitive; [apply (Budget.room G (a 16))|].
 exact (Formation.reserve G (TraceEntry.initial a) (a 0) 1026 2 ltac:(lia) ltac:(lia) frame paid).
Qed.

Theorem from_entry G a tags (entry : derives G (TraceEntry.entry a))
 (tagger : derives G (SubjectTags.model (Storage.ceiling (a 0)) tags)) :
 derives G (And (Classifier.formed (a 0) (a 1) tags)
  (And (Depth.tree (a 18) (a 19) Original.proof four) (Le four (a 8)))).
Proof.
 pose (env := and_left _ _ _ (and_right _ _ _ entry)).
 pose (r := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ entry))).
 pose (point := and_left _ _ _ r).
 pose (sizes := and_right _ _ _ (and_right _ _ _ r)).
 pose (price := and_right _ _ _ (and_right _ _ _ sizes)).
 pose (raw := Resources.original _ _ env).
 pose (canonical := Classifier.from_models G (a 0) (a 1) tags raw tagger (width _ _ entry)).
 pose (source := and_right _ _ _ point).
 pose (c := ArithmeticSourceRootReserve.large _ _ _ _ _ raw source).
 pose (small := transitive _ _ _ _ (ArithmeticNumeralDeductions.order 256 4 ltac:(lia) G) c).
 apply and_intro; [exact canonical|]. apply and_intro; [|exact small].
 apply (height _ _ _ _ (Resources.depth _ _ env) price).
 - exact (Payment.within _ _ _ _ _ 0 (and_left _ _ _ canonical)).
 - exact (transitive _ _ _ _ small (Payment.within _ _ _ _ _ 0 source)).
Qed.
Print Assumptions height.
Print Assumptions width.
Print Assumptions from_entry.
