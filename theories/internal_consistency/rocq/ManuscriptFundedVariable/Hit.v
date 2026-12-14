(** Both offsets in the selected branch come from the original tape. *)
From ManuscriptFundedLookup Require Selected.
From ManuscriptFundedVariable Require Visit.
From ManuscriptFundedStructural Require Stage.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticOrderDeductions.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem offsets:Visit.selected.
Proof.
 intros G e v s a ps n g tape w m D eq.
 pose(r:=Stage.roots D);pose(fees:=Stage.fees D).
 eapply(ManuscriptFundedLookup.Selected.at_tip G e w tape(v 6)n(a 2)(a 6)(w 17)(Stage.setup D)(Stage.geometry D)).
 - part fees.
 - eapply right_equality;[apply ArithmeticEquality.symmetry;part fees|apply reflexive].
 - part r.
 - part r.
 - part r.
 - exact(Visit.depth D).
 - exact(Visit.context_row D).
 - exact(Stage.history D).
 - eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|exact eq|apply eq_reflexivity|exact(Visit.old_lookup D)].
 - exact(Visit.classifier D).
Qed.
Print Assumptions offsets.

(** Selecting a variable needs only its literal incoming rule and the
    comparison with the cutoff of the actual cut tape. *)
Theorem plan G e v s a ps n g tape w m
 (D:Stage.data G RuleGraph.variable true e v s a ps n g tape w m)
 (eq:derives G(Eq(a 5)(w 5))):
 CutPlan.plan G Frame.rel true e v s RuleGraph.variable a ps.
Proof.
 pose(images:=offsets _ _ _ _ _ _ _ _ _ _ _ D eq).
 exact(ManuscriptFundedVariable.Selected.from_offsets G _ _ _ _ _ _ _ _
   (Stage.setup D)(Stage.geometry D)(Stage.fees D)(Stage.ready D)(Stage.fields D)(Stage.history D)(Stage.syntax D)
   (Stage.num D)(Stage.context_row D)(Stage.guard D)(Depth.crossings(Visit.decoded D))eq(Stage.children D)
   (and_left _ _ _ images)(and_right _ _ _ images)).
Qed.
Print Assumptions plan.
