(** Attach the two internally solved sorted subtrees to an original product
    terminal. A caller supplies methods only at their reachable variable
    and application sites, after the physical child data have been opened. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypedSourceLeafPackets ArithmeticTypingContext
 ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticCallBounds ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteGraph
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicProductSource ArithmeticFusedSymbolicRecursiveBinder
 ArithmeticFusedSymbolicProductTerminal ArithmeticFusedSymbolicSortedChildren ArithmeticFusedSymbolicSortedInduction ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicSortedGraph
 ArithmeticFusedSymbolicSortedReach ArithmeticFusedSymbolicSortedTerminals ArithmeticTypingRowDescent.
Module ArithmeticFusedSymbolicProductSubtree.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation st:=ArithmeticFusedSymbolicSite.state. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation state:=ArithmeticFusedSymbolicSortedSite.state.
Local Abbreviation result:=ArithmeticFusedSymbolicSortedSite.result. Local Abbreviation vertex:=ArithmeticFusedSymbolicSortedGraph.vertex. Local Abbreviation cases:=ArithmeticFusedSymbolicSortedTerminals.cases.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation pi:=(binary TPi). Local Abbreviation fields:=ArithmeticFusedSymbolicProductSource.fields. Local Abbreviation kids:=ArithmeticFusedSymbolicRecursiveBinder.children.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Definition first (s:nat->term)D A j a v L:=ArithmeticFusedSymbolicSortedChildren.left j (s 0)(s 1)(s 2)(s 3)A a(s 12)D v L.
Definition second (s:nat->term)D A B j b v K:=ArithmeticFusedSymbolicSortedChildren.right j (s 0)(s 1)(s 2)A B b(s 12)D v K.
Definition branches G Q Z p (s:nat->term)D A B:=forall J f j a av b bv c cv v L K,mv G J f->
 derives J (Eq (rn f(s 15))(Succ j))->
 derives J (fields (rename_parameters f Q)j(Succ(rn f(s 0)))(rn f(s 1))(rn f A)(rn f B)(rn f(s 5))a av b bv c cv)->
 derives J (kids (rename_parameters f Q)(ren f p)false (rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f A)(rn f B)(rn f(s 6))(rn f(s 7))(rn f(s 8))(rn f(s 12))v L K)->
 let l:=first (ren f s)(rn f D)(rn f A)j a v L in let r:=second (ren f s)(rn f D)(rn f A)(rn f B)j b v K in
 ((derives J (state (rename_parameters f Q)(rename_parameters f Z)(ren f p)l)->cases J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(vertex l))*
  (derives J (result (rename_parameters f Z)l)->derives J (state (rename_parameters f Q)(rename_parameters f Z)(ren f p)r)->cases J (rename_parameters f Q)(rename_parameters f Z)(ren f p)(vertex r)))%type.
Definition at_site G Q Z p q s D C A B (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G (price Q Z))
 (mp:derives G (frame p))(site:derives G (st Q p q s))(w:derives G (win (normal_bound Q)(s 1)D))(form:derives G (ty Z (s 0)D(s 11)C))
 (shape:derives G (Eq(s 4)(pi A B)))(go:branches G Q Z p s D A B):derives G (ty Z (s 0)D(s 8)(s 11)).
Proof.
 eapply ArithmeticFusedSymbolicProductTerminal.at_site;[exact mq|exact mz|exact incl|exact pay|exact mp|exact site|exact w|exact shape|].
 intros J f j a av b bv c cv v L K m eq source ops;destruct (go J f j a av b bv c cv v L K m eq source ops) as [ls rs].
 pose (P:=rename_parameters f Q);pose (V:=rename_parameters f Z);pose (pp:=ren f p);pose (s1:=ren f s).
 pose (l:=first s1 (rn f D)(rn f A)j a v L). pose (r:=second s1 (rn f D)(rn f A)(rn f B)j b v K).
 pose proof (m _ mq) as mm;rewrite conditions_rename in mm. pose proof (m _ mz) as zz;rewrite conditions_rename in zz.
 pose proof (m _ incl) as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii. pose proof (m _ pay) as budget;rewrite ArithmeticFusedSymbolicLambdaReturn.price_ren in budget.
 pose proof (m _ mp) as fp;rewrite ArithmeticParallelPassObservation.frame_rename in fp.
 assert (age:derives J (Le j(low P))) by (eapply ArithmeticCallBounds.forget_successor;eapply left_equality;[exact eq|exact (m _ (and_left _ _ _ site))]).
 pose proof (m _ w) as ww;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren in ww.
 pose proof (m _ form) as formation;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in formation.
 pose (context:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ zz)formation).
 assert (left0:derives J (state P V pp l)) by (eapply ArithmeticFusedSymbolicSortedChildren.domain;[exact age|exact source|exact ops|exact ww|exact context]).
 pose (leftT:=ArithmeticFusedSymbolicSortedInduction.subtree J P V pp (vertex l)l mm zz ii budget fp (ls left0) left0 (ArithmeticFusedSymbolicSortedReach.root _ _ _ _ _ left0)).
 assert (right0:derives J (state P V pp r)) by (eapply ArithmeticFusedSymbolicSortedChildren.codomain;[exact mm|exact zz|exact ii|exact budget|exact age|exact source|exact ops|exact ww|exact leftT]).
 apply and_intro;[exact leftT|exact (ArithmeticFusedSymbolicSortedInduction.subtree J P V pp (vertex r)r mm zz ii budget fp (rs leftT right0) right0 (ArithmeticFusedSymbolicSortedReach.root _ _ _ _ _ right0))].
Qed.
End ArithmeticFusedSymbolicProductSubtree.
Print Assumptions ArithmeticFusedSymbolicProductSubtree.at_site.
