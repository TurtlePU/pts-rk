(** Open a measured classifier for a physical typing child while elaborating
    its parent. The source proof, tagger and occurrence come from that parent. *)
From Stdlib Require Import List Lia.
From ManuscriptWholeStart Require Formation.
From ManuscriptWholePair Require Schema Request Walk Children.
From ManuscriptFormationOffer Require Measured.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptComparisonNodes Require SelectedNode ClauseView.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Arguments SelectedNode.root {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Theorem at_typing_slot G e c v k a b i d D s T
 (site:Walk.site G e c v k a b)(world:Schema.world G e)(source:derives G(Request.source(t e)(e 1)c v))
 (index:i<SubjectTags.kids k)(judgment:derives G(Eq(nth i(ClauseView.subjudgments k a)Zero)(tj d D s T))):
 derives G(Measured.result(Trace.target(t e)(e 1)d D T(SelectedNode.subtree k b i))).
Proof.
 pose(loc:=Children.at_slot G(t e 20)(t e 8)c k b i index(SelectedNode.root site)
   (and_left _ _ _(and_right _ _ _ source),Payment.within _ _ _ _ _ 0(and_left _ _ _ source))).
 eapply(Formation.tagged _ _ _ _ _ _ _ _ (Agreement.entry _ _ _ world)).
 - destruct world;assumption.
 - exact(two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)judgment(SelectedNode.children site i index)).
 - exact(and_left _ _ _ loc).
Qed.
Print Assumptions at_typing_slot.
