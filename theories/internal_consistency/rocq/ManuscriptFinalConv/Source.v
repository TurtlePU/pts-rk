(** Conversion's second physical child gives both the measured formations at
    its declared universe and the signed equality on the zero-rank translation. *)
From Stdlib Require Import List Lia.
From ManuscriptWholePair Require Walk Schema Request Children.
From ManuscriptWholeSourceWalk Require Occurrence.
From ManuscriptMeasuredProductRule Require Endpoint.
From ManuscriptLambdaFinish Require Endpoint.
From ManuscriptFormationEquality Require Joint.
From ManuscriptMeasuredRules Require Classifier.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptHeightEquality Require Resources TraceEntry Formation Endpoint.
From ManuscriptFormationHeight Require Original.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptUntaggedEquality Require OccurrenceRows.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTypedSourceTreeViews ArithmeticBoundedDigits.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation t:=Schema.trace.
Local Abbreviation k:=SubjectTags.conversion_case.
Local Abbreviation rn:=rename_term.
Local Arguments SelectedNode.children {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.root {G W R V H p d C s T x l k a b}.
Definition key (b:env):=SelectedNode.subtree k b 1.
Definition judgment (a:env):=ej(a 0)(a 1)(a 5)(a 6)(unary TSort(a 7)).
Section Physical.
Variables (G:list formula)(e:env)(c:term)(v a b:env).
Context (world:Schema.world G e)(inputs:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v k a b).
Let entry:=Agreement.entry _ _ _ world.
Let frame:=and_left _ _ _ entry.
Let md:=and_left _ _ _(and_right _ _ _ entry).
Let source:=and_left _ _ _ inputs.
Let size:=Payment.within _ _ _ _ _ 0(and_left _ _ _ source).
Let occurs:=and_left _ _ _(and_right _ _ _ source).
Let width:=Formation.original_width _ _ _ frame(and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
Definition child:derives G(fact(t e 21)(Succ(t e 20))Tree[key b;judgment a]):=
 SelectedNode.children site 1 ltac:(cbn;lia).
Let loc:=Children.at_slot G(t e 20)(t e 8)c k b 1 ltac:(cbn;lia)(SelectedNode.root site)(occurs,size).
Lemma cap:derives G(Le(key b)(t e 8)).
Proof. exact(PhysicalOccurrence.below_root _ _ _ _
 (Payment.within _ _ _ _ _ 0(and_left _ _ _(and_left _ _ _(and_right _ _ _ frame))))
 (Payment.within _ _ _ _ _ 0 child)(and_left _ _ _ loc)). Qed.
Theorem sides:derives G(Joint.sides(t e 0)(key b)(a 0)(a 1)(a 5)(a 6)(unary TSort(a 7))).
Proof.
 pose(result:=Occurrence.at_occurrence ManuscriptMeasuredProductRule.Endpoint.at_rule
  ManuscriptLambdaFinish.Endpoint.lambda G(t e)(key b)(judgment a)entry child(and_left _ _ _ loc)).
 rewrite Classifier.components in result.
 exact(Joint.read _ _ _ _ _ _ _ _ _ _ width child(and_left _ _ _ result)).
Qed.
Definition replay (G:list formula)(e a b:env)(Z:formula):=forall J f z,mv G J f->
 derives J(Le z(rn f(t e 12)))->
 derives J(ArithmeticBoundedDigits.digitF(rn f(t e 14))(rn f(t e 13))
   (ManuscriptUntaggedEquality.Occurrence.position(act f(t e))(rn f(key b)))z)->
 derives J(OccurrenceRows.packet(act f(t e))z(rn f(a 2))(rn f(a 5))(rn f(a 6)))->
 derives J(rename_formula f Z).
Theorem signed Z (use:replay G e a b Z):derives G Z.
Proof.
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G(t e 20)(t e 0)(t e 21)(t e 1)op xs
   width(and_left _ _ _ frame)(Resources.original _ _ md)).
 pose(tree:=copy _ _ child).
 pose(dep:=Original.from_tree _ _ _ _ _ _ _ (Resources.original _ _ md)(Resources.depth _ _ md)
  ltac:(do 7 eapply and_right;exact entry)tree).
 eapply(ManuscriptHeightEquality.Endpoint.at_height G(t e)(key b)(key b)(a 0)(a 1)(a 5)(a 6)
   (unary TSort(a 7))(a 2)Z md tree dep cap).
 - apply copy. exact(ManuscriptGeneratedComparison.Conversion.number G (TraceEntry.initial(t e)) a (SelectedNode.premises site)).
 - exact use.
Qed.
End Physical.
Print Assumptions sides.
Print Assumptions signed.
