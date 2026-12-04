(** Split the actual image of the principal application in the cut and
    offset graphs. The output judgment is identified at these same fields. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftNodeView ArithmeticBinaryConstructors
 ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticTypedSourceApplicationRules
 ArithmeticTypedSourceTreeViews ArithmeticDomainSyntax ArithmeticOffsetShiftProgram.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptErasureSubstitute Require FullNodes.
From ManuscriptFormationGraph Require CutFrames CutAppView CutSpine RuleGraph.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Local Abbreviation ap:=(binary TApp).
Local Abbreviation image mode e w:=(CutSpine.act_term mode e(w 5)(w 4)).
Lemma moved mode e w x y f:rename_formula f(image mode e w x y)=image mode(act f e)(act f w)(rn f x)(rn f y).
Proof. destruct mode;unfold CutSpine.act_term,ArithmeticOffsetShiftProgram.fact;rewrite fact_rename;reflexivity. Qed.
Lemma split G mode e w op arg top Z
 (raw:derives G(model(e 5)(e 6)(Succ(e 5))))
 (offset:derives G(ArithmeticOffsetShiftProgram.model(e 19)(e 6)(Succ(e 5))(e 20)(Succ(e 19))))
 (row:derives G(image mode e w(ap op arg)top))
 (use:forall J f x y,mv G J f->derives J(Eq(rn f top)(ap x y))->
 derives J(image mode(act f e)(act f w)(rn f op)x)->
 derives J(image mode(act f e)(act f w)(rn f arg)y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct mode.
 - exact(FullNodes.application _ _ _ _ _ _ _ _ _ raw row use).
 - eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticOffsetShiftNodeView.node_view _ AppNode _ _ _ _ _ _ _ _ _ offset row)].
   match goal with |-derives (?A::?J) _=>pose(r:=here J A);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(e 19)A)end.
   eapply(use _ _ (Var 1)(Var 0)m);[exact(and_left _ _ _ r)|exact(and_left _ _ _(and_right _ _ _ r))|exact(and_right _ _ _(and_right _ _ _ r))].
Qed.
Theorem read G mode e w a Y Z
 (raw:derives G(model(e 5)(e 6)(Succ(e 5))))
 (offset:derives G(ArithmeticOffsetShiftProgram.model(e 19)(e 6)(Succ(e 5))(e 20)(Succ(e 19))))
 (syntax:derives G(CutFrames.syntax mode e w(RuleGraph.label RuleGraph.application a)Y))
 (use:forall J f fn arg,mv G J f->
 derives J(Eq(rn f(a 0))(rn f(w 0)))->derives J(Eq(rn f(a 1))(rn f(w 1)))->
 derives J(Eq(tj(rn f(w 2))(rn f(w 3))(ap fn arg)(rn f(w 17)))(rn f Y))->
 derives J(image mode(act f e)(act f w)(rn f(a 6))fn)->
 derives J(image mode(act f e)(act f w)(rn f(a 7))arg)->
 derives J(image mode(act f e)(act f w)(rn f(a 8))(rn f(w 17)))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(parts:=CutAppView.read _ false mode e w a Y syntax).
 pose(tail:=and_right _ _ _(and_right _ _ _ parts)).
 pose(terms:=and_right _ _ _ tail).
 eapply(split _ mode e w(a 6)(a 7)(w 16) _ raw offset(and_left _ _ _ terms)).
 intros J f fn arg m shape l r.
 pose proof(m _ (and_left _ _ _ tail))as named;cbn[rename_formula]in named;rewrite ArithmeticTypedSourceTreeViews.tj_rename in named.
 apply(use J f fn arg m(m _ (and_left _ _ _ parts))(m _ (and_left _ _ _(and_right _ _ _ parts))));try assumption.
 - apply ArithmeticEquality.symmetry;eapply ArithmeticEquality.transitivity;[exact named|].
   apply ArithmeticTypedSourceApplicationRules.tj_equal;first[exact shape|apply eq_reflexivity].
 - pose proof(m _ (and_right _ _ _ terms))as final;change(derives J(rename_formula f(image mode e w(a 8)(w 17))))in final;rewrite moved in final;exact final.
Qed.
Print Assumptions read.
