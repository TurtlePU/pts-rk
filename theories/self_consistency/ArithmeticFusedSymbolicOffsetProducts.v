(** Initialize the two actual product subtrees with the telescope
    descending from the original capture. Each subtree now asks only
    for its reachable application judgments. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticFusedSymbolicProductSource ArithmeticFusedSymbolicRecursiveBinder
 ArithmeticFusedSymbolicProductSubtree ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicSortedGraph ArithmeticFusedSymbolicSortedLeaves ArithmeticFusedSymbolicSortedVariable
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetBinder ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicLambdaReturn ArithmeticTypedSourceTransfer
 ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicOffsetProducts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation at0:=ArithmeticFusedSymbolicOffsetSite.site.
Local Abbreviation st:=ArithmeticFusedSymbolicSortedSite.state. Local Abbreviation result:=ArithmeticFusedSymbolicSortedSite.result. Local Abbreviation vertex:=ArithmeticFusedSymbolicSortedGraph.vertex.
Local Abbreviation srt:=(unary TSort). Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation app:=ArithmeticFusedSymbolicSortedVariable.application. Local Abbreviation branch:=ArithmeticFusedSymbolicProductSubtree.branches.
Local Abbreviation first:=ArithmeticFusedSymbolicProductSubtree.first. Local Abbreviation second:=ArithmeticFusedSymbolicProductSubtree.second.
Local Abbreviation fields:=ArithmeticFusedSymbolicProductSource.fields. Local Abbreviation kids:=ArithmeticFusedSymbolicRecursiveBinder.children.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let pp:=constr:(and_right _ _ _ h) in field pp].
Definition applications G Q Z p (s:nat->term)D A B:=forall J f j a av b bv c cv v L K,mv G J f->
 derives J (Eq (rn f(s 15))(Succ j))->
 derives J (fields (rename_parameters f Q)j(Succ(rn f(s 0)))(rn f(s 1))(rn f A)(rn f B)(rn f(s 5))a av b bv c cv)->
 derives J (kids (rename_parameters f Q)(ren f p)false (rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f A)(rn f B)(rn f(s 6))(rn f(s 7))(rn f(s 8))(rn f(s 12))v L K)->
 let l:=first (ren f s)(rn f D)(rn f A)j a v L in let r:=second (ren f s)(rn f D)(rn f A)(rn f B)j b v K in
 ((derives J (st (rename_parameters f Q)(rename_parameters f Z)(ren f p)l)->app J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(vertex l))*
  (derives J (result (rename_parameters f Z)l)->derives J (st (rename_parameters f Q)(rename_parameters f Z)(ren f p)r)->app J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(vertex r)))%type.
Definition cases G Q F T H budget r p s D A B (ready:derives G(cfg Q F T H budget r))(incl:derives G(inc Q(target F T H)))
 (pay:derives G(price Q(target F T H)))(fr:derives G(frame p))(start:derives G(at0 Q F r(s 0)(s 2)(s 1)D(s 3)))
 (ap:applications G Q(target F T H)p s D A B):branch G Q(target F T H)p s D A B.
Proof.
 intros J f j a av b bv c cv v L K m age source ops;destruct(ap J f j a av b bv c cv v L K m age source ops) as [dl dr].
 pose (P:=rename_parameters f Q);pose (F0:=O.rename_parameters f F);pose (r0:=ren f r);pose(s0:=ren f s);pose(Z:=target F0 (rn f T)(rn f H)).
 pose (l:=first s0(rn f D)(rn f A)j a v L);pose(z:=second s0(rn f D)(rn f A)(rn f B)j b v K).
 pose proof (m _ ready) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr. pose proof(m _ incl) as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii.
 pose proof (m _ pay) as pp;rewrite ArithmeticFusedSymbolicLambdaReturn.price_ren in pp. pose proof(m _ fr) as fp;rewrite ArithmeticParallelPassObservation.frame_rename in fp.
 pose proof(m _ start) as before;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in before.
 split.
 - intro ls;exact (ArithmeticFusedSymbolicSortedVariable.cases J P F0 (rn f T)(rn f H)(rn f budget)r0(ren f p)l rr ii pp fp ls before (dl ls)).
 - intros value rs. apply (ArithmeticFusedSymbolicSortedVariable.cases J P F0 (rn f T)(rn f H)(rn f budget)r0(ren f p)z rr ii pp fp rs);[|exact (dr value rs)].
   pose (rc:=ArithmeticFusedSymbolicSortedLeaves.source J P Z(ren f p)z rs).
   pose (bs:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)[Succ(z 1);z 2;z 5;srt(z 6)]i rc)).
   eapply (ArithmeticFusedSymbolicOffsetBinder.advance J P F0 (rn f T)(rn f H)(rn f budget)r0(s0 0)(s0 2)(s0 1)(rn f D)(s0 3)(rn f A)(v 5)(v 0)(v 1)(v 3));
   [exact rr|exact before|exact (ArithmeticCallBounds.forget_successor _ _ _ (bs 0))|exact (bs 1)|field ops|].
   exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ops)))))))).
Qed.
End ArithmeticFusedSymbolicOffsetProducts.
Print Assumptions ArithmeticFusedSymbolicOffsetProducts.cases.
