(** The first two premises of either binder rule are genuine formations.
    Opening their weakening requests pins both grades on any replay plan. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedFrame Require Frame.
From ManuscriptCutOffset Require Actions.
From ManuscriptFormationGraph Require CutBranches CutPlan RuleGraph TaggedReplay.
From ManuscriptFormationHeight Require DepthView.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptShiftNodes Require Edges.
From ManuscriptShiftChoice Require Ports.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row k c := (RuleGraph.kids (TaggedReplay.instruction k) c).
Definition ports G e v op a ps b := forall i y,nth_error(row op b)i=Some y->
 CutBranches.port G Frame.rel false e v(CutPlan.at_slot ps i)(CutPlan.at_slot(row op a)i)y.
Theorem ranks G e v op a ps b
 (binder : {op=SubjectTags.product_case}+{op=SubjectTags.lambda_case})
 (md : derives G (model(e 5)(e 6)(Succ(e 5)))) (table : derives G(Actions.physical e))
 (kids : CutPlan.source_children G e v ps(row op a)) (issued : ports G e v op a ps b) :
 Edges.ranks G op a b.
Proof.
 destruct binder as [eqop|eqop]; subst op.
 all:split.
 all:first[eapply Ports.rank;[exact md|exact table|exact(snd(kids 0 ltac:(cbn;lia)))|exact(issued 0 _ eq_refl)]|
           eapply Ports.rank;[exact md|exact table|exact(snd(kids 1 ltac:(cbn;lia)))|exact(issued 1 _ eq_refl)]].
Qed.
Print Assumptions ranks.
