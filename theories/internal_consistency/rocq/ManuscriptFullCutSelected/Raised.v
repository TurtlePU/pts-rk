(** On a selected cut, weaken the actual donor at zero by the number of
    retained binders. Read the full offset at the key chosen by that replay. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionVariableValues ArithmeticCallArguments ArithmeticAdditionOrder ArithmeticTermTowerBounds.
From ManuscriptFormationGraph Require CutFrames CutBranches CutPlan CutState RuleGraph.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedVariable Require Visit Hit Donor.
From ManuscriptFundedStructural Require Stage.
From ManuscriptShiftInduction Require Borrowed Selected Emit.
From ManuscriptShiftSchema Require Schema Models.
From ManuscriptShiftHandler Require Handler.
From ManuscriptShiftNodes Require Graph.
From ManuscriptShiftReadback Require Readback.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Section SelectedVariable.
Context {G e v s a ps n g tape w m}
 (site : Stage.data G RuleGraph.variable true e v s a ps n g tape w m)
 (hit : derives G (Eq (a 5) (w 5))).
Local Notation target := (tj (w 2) (w 3) (w 16) (w 17)).
Local Notation base := (cj (w 2) (w 3)).

Lemma subject :
 derives G (CutSpine.act_term false e Zero (w 5) (e 16) (w 16)).
Proof.
 pose (edges := Hit.offsets _ _ _ _ _ _ _ _ _ _ _ site hit).
 pose (number := two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _) hit (Visit.number site)).
 pose (same := ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _
   (Stage.dest site) number (Visit.subject site)).
 exact (ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _
   (eq_reflexivity _ _) (eq_reflexivity _ _) (eq_reflexivity _ _)
   (ArithmeticEquality.symmetry _ _ _ same) (and_left _ _ _ edges)).
Qed.

Theorem from_context p h full marks Z
 (tables : derives G (Models.models e))
 (donor : derives G (Schema.tag e true (e 9) full marks))
 (ctx : derives G (CutState.stored e base p h))
 (cap : derives G (Le (Add h (e 11)) (e 8)))
 (use : Readback.use G e target (Add h (e 11)) Zero (w 5) full Z) : derives G Z.
Proof.
 pose (geo := Stage.geometry site). pose (setup := Stage.setup site).
 pose (edges := Hit.offsets _ _ _ _ _ _ _ _ _ _ _ site hit).
 pose (crossed := Depth.crossings (Visit.decoded site)).
 pose (layout := and_intro _ _ _ (and_intro _ _ _ (Stage.history site) (Stage.syntax site))
   (Frame.validate _ _ _ _ _ (Stage.num site) (Stage.context_row site))).
 pose (original := and_right _ _ _ (and_right _ _ _ setup)).
 assert (extra : derives G (subst_formula e Models.X)) by (rewrite Models.applied; exact tables).
 pose (answer := Borrowed.run G Schema.K Models.X e w tape (RuleGraph.label RuleGraph.variable a)
   (v 3) (v 6) n g (w 16) (w 17) (e 11) p h Schema.bounded_K Handler.all extra geo setup
   (Stage.fees site) (Stage.roots site) layout crossed subject (and_right _ _ _ edges)
   (and_right _ _ _ original) ctx cap).
 pose (head := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ geo))).
 pose (tree := two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _) head (and_left _ _ _ original)).
 pose (board := transitive _ _ _ _ (Donor.images _ _ (Stage.fees site))
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G (e 7)) (Stage.price site))).
 pose (small := right_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ (Stage.same site)) board).
 pose (physical := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ geo))))).
 pose (mem := Graph.from_edge G (e 1) (e 5) (e 6) _ _ _ _ _ _ _ _
   (Models.graph _ _ tables) (Models.room _ _ tables) small subject).
 pose (im := Graph.copy _ _ _ _ _ _ _ _ _ _ _ _ mem (Stage.dest site) physical small subject).
 assert (known : derives G (Selected.answer Schema.K e (e 9)
   (tj (e 12) (e 13) (e 16) (e 14)) target (Add h (e 11)))).
 { exact (Emit.retarget G Schema.K e _ _ _ _ _ _ _ (eq_reflexivity _ _) head (eq_reflexivity _ _)
     (transitive _ _ _ _ cap (CutBranches.cap_width _ _ setup)) answer). }
 refine (Readback.read G e _ _ _ _ _ _ _ _ _ _ _ _ _ _ Z (Stage.wq site)
   (Stage.dest site) (Models.fresh _ _ tables) tree donor im _ _ known use).
 - eapply left_equality; [apply ArithmeticEquality.symmetry,ArithmeticAdditionOrder.left_zero|].
   exact (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 tree) (Stage.wq site)).
 - exact (transitive _ _ _ _ crossed (Stage.wq site)).
Qed.
End SelectedVariable.
Print Assumptions from_context.
