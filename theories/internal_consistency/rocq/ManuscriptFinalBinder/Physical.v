(** Recover the faithful-extension site from the node opened by Walk.run.
    Slot zero is the domain in both layouts. The remaining original slots
    are retained verbatim, including the untagged family of a lambda. *)
From Stdlib Require Import List Lia.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptFaithfulBinderFunds Require Binders.
From ManuscriptFaithfulBinderUse Require Source.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptComparisonNodes Require SelectedNode ClauseView.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticCallArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.

Definition rule (product : bool) := if product then SubjectTags.product_case else SubjectTags.lambda_case.
Definition domain (product : bool) (b : env) := if product then b 7 else b 8.
Definition tail (product : bool) (b : env) := if product then [b 8] else [b 9;b 10].
Local Arguments SelectedNode.raw_root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.original_judgment {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.

Theorem from_site G e c v product a b (world : Schema.world G e)
 (req : derives G (Request.inputs (Schema.trace e) (e 1) c v))
 (site : Walk.site G e c v (rule product) a b) :
 Source.data G product (Schema.trace e) (e 1) a (domain product b) (tail product b).
Proof.
 pose (src := and_left _ _ _ req).
 pose (node := SelectedNode.raw_root site).
 pose (label := SelectedNode.original_judgment site).
 assert (key : derives G (Eq (Binders.parent product a (domain product b) (tail product b)) c)).
 { destruct product; exact node. }
 constructor.
 - exact world.
 - eapply two_equal; [exact (symmetry _ _ _ key)| |exact (and_left _ _ _ src)].
   destruct product; exact (symmetry _ _ _ label).
 - pose (pos := and_left _ _ _ (and_right _ _ _ src)).
   pose (use := eq_subst G c _ (PhysicalOccurrence.occurs
     (shift_term (Schema.trace e 20)) (shift_term (Schema.trace e 8)) (Var 0)) (symmetry _ _ _ key)).
   unfold inst in use; rewrite !PhysicalOccurrence.occurs_sub,!instantiate_shift_term in use.
   exact (use pos).
 - destruct product; exact (SelectedNode.premises site).
 - destruct product; exact (SelectedNode.children site 0 ltac:(cbn;lia)).
Qed.
Print Assumptions from_site.
