(** Install the complete request for a selected physical port. The target
    telescope may come from an extension and its models may be private. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalChild Require Bank Prepare.
From ManuscriptWholePair Require Walk Schema Children Request.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptFormationOffer Require Measured.
From ManuscriptComparisonNodes Require SelectedNode ClauseView.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Formation.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Schema.trace.
Local Arguments SelectedNode.root {G W R V H p d C s T x l k a b}.
Theorem at_slot G e c v k a b i j x l d C s T (edge:Children.port k i j x l)
 (world:Schema.world G e)(site:Walk.site G e c v k a b)(calls:Walk.children G e k a b)
 (req:derives G(Request.inputs(t e)(e 1)c v))
 (judgment:derives G(Eq(nth i(ClauseView.subjudgments k a)Zero)(tj d C s T)))
 J f (m:mv G J f) z u r
 (digit:derives J(Request.stage(t(act f e))(rn f(SelectedNode.subtree k b i))z))
 (choice:derives J(Measured.data(Trace.target(t(act f e))(rn f(e 1))(rn f d)(rn f C)(rn f T)
  (rn f(SelectedNode.subtree k b i)))u))
 (bank:Bank.ready J(act f e)(rn f d)(rn f C)r z):
 derives J(Request.result(Bank.layout(rn f d)(rn f C)(rn f s)(rn f T)(rn f(b x))(rn f(b l))u r z)).
Proof.
 pose(data:=Prepare.from_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ edge world site req judgment J f m z u r digit choice bank).
 destruct data as [fit label query].
 exact(Walk.at_port _ _ _ _ _ _ _ _ _ _ _ edge site calls J f m _ eq_refl eq_refl
   fit label(and_right _ _ _ query)).
Qed.
Print Assumptions at_slot.
