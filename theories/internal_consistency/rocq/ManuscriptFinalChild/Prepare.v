(** Install the complete request for a selected physical port. The target
    telescope may come from an extension and its models may be private. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalChild Require Bank.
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
Record data G e p j u:Type:=Data {
 fits:Schema.fit G e u;
 judgment:derives G(Eq j(tj(u 0)(u 1)(u 2)(u 3)));
 inputs:derives G(Request.inputs(t e)(e 1)p u)
}.
Theorem from_rows G e c v k a b i j x l d C s T (edge:Children.port k i j x l)
 (world:Schema.world G e)(site:Walk.site G e c v k a b)
 (req:derives G(Request.inputs(t e)(e 1)c v))
 (judgment:derives G(Eq(nth i(ClauseView.subjudgments k a)Zero)(tj d C s T)))
 J f (m:mv G J f) z u r
 (digit:derives J(Request.stage(t(act f e))(rn f(SelectedNode.subtree k b i))z))
 (choice:derives J(Measured.data(Trace.target(t(act f e))(rn f(e 1))(rn f d)(rn f C)(rn f T)
  (rn f(SelectedNode.subtree k b i)))u))
 (bank:Bank.ready J(act f e)(rn f d)(rn f C)r z):
 data J(act f e)(rn f(SelectedNode.subtree k b i))(rn f(nth i(ClauseView.subjudgments k a)Zero))
  (Bank.layout(rn f d)(rn f C)(rn f s)(rn f T)(rn f(b x))(rn f(b l))u r z).
Proof.
 pose(ent:=Agreement.entry _ _ _ world).
 pose(source:=and_left _ _ _ req).
 pose(old:=Payment.within _ _ _ _ _ 0(and_left _ _ _ source)).
 pose(occ:=and_left _ _ _(and_right _ _ _ source)).
 pose(top:=and_left _ _ _(and_left _ _ _(and_right _ _ _(and_left _ _ _ ent)))).
 pose(root:=PhysicalOccurrence.below_root _ _ _ _ (Payment.within _ _ _ _ _ 0 top) old occ).
 pose(rel:=Children.at_slot G (t e 20)(t e 8)c k b i ltac:(destruct edge;cbn;lia)(SelectedNode.root site)(occ,old)).
 pose(smaller:=ArithmeticCallBounds.forget_successor _ _ _(and_right _ _ _ rel)).
 pose(src:=Formation.original_width _ _ _ (and_left _ _ _ ent)(and_left _ _ _(and_right _ _ _(and_right _ _ _ ent)))).
 pose(rows:=Children.inspect _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ edge site).
 pose proof(m _ judgment)as jud;cbn[rename_formula]in jud;rewrite ArithmeticTypedSourceTreeViews.tj_rename in jud.
 pose proof(m _ (and_left _ _ _ rows))as raw;rewrite fact_rename in raw.
 pose proof(m _ (and_right _ _ _ rows))as tags;unfold SubjectTags.row in tags;rewrite fact_rename in tags;
 cbn [map rename_term]in tags;rewrite TagPackets.ceiling_ren in tags.
 pose(child:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)jud raw).
 constructor.
 - exact(Bank.fits _ _ _ _ _ _ _ _ _ _ _ _ bank(m _ src)child tags choice).
 - exact jud.
 - pose proof(m _ (and_left _ _ _ rel))as child_occ;rewrite PhysicalOccurrence.occurs_ren in child_occ.
   apply and_intro;[exact(and_intro _ _ _ child(and_intro _ _ _ child_occ tags))|].
   apply and_intro.
   + exact(and_intro _ _ _ (and_left _ _ _ choice)
     (and_intro _ _ _ (and_left _ _ _(and_right _ _ _ choice))
     (transitive _ _ _ _ (and_right _ _ _(and_right _ _ _ choice))(m _ (transitive _ _ _ _ smaller root))))).
   + apply and_intro;[exact(Bank.telescope _ _ _ _ _ _ bank)|].
     apply and_intro;[exact(Bank.models _ _ _ _ _ _ bank)|].
     repeat first [apply and_intro|exact digit|exact(Bank.source_tags _ _ _ _ _ _ bank)|
       exact(Bank.context_terms _ _ _ _ _ _ bank)|exact(Bank.context_grades _ _ _ _ _ _ bank)|
       exact(Bank.ambient_raw _ _ _ _ _ _ bank)|exact(Bank.fee _ _ _ _ _ _ bank)|
       exact(Bank.six_width _ _ _ _ _ _ bank)|exact(Bank.label_width _ _ _ _ _ _ bank)].
Qed.
Print Assumptions from_rows.
