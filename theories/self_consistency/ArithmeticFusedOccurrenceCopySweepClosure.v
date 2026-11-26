(** The projected operator of each retained application takes the same
    query through the actual decorated child graph. Retained binders
    use the two physical lambda prices. Both directions are internal. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticRankedCompactRows ArithmeticRankedSubstitutionNodeData ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticUniformSweepSite ArithmeticUniformSweepStructural ArithmeticUniformSweepNodeFrame
 ArithmeticLiftedPassEdges ArithmeticLiftedPassRows ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyCanonicalBinders
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticDevelopedObservedNode ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyDeep
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyRetain ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyDeadline ArithmeticFusedSelectedOrigins.
Module ArithmeticFusedOccurrenceCopySweepClosure.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation motive:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation lexical:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lexical Q).
Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested lexical Q)Q)).
Local Abbreviation pass:=ArithmeticLiftedPassRows.edge. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation rule:=ArithmeticFusedOccurrenceCopyDeadline.retained_rule.
Theorem forward G Q p n t l u z i j d g h e v f
 (old:derives G(entry(pars p)d n t l g h))(new:derives G(entry(pars p)e n u z v f))(E:derives G(pass p n t l u z))
 (H:derives G(Not(shape true u)))(q:derives G(key(motive Q)true p n t l i j)):derives G(key(motive Q)true p n u z i j).
Proof.
 pose(left:=fun r=>ArithmeticRankedCompactRows.field G(pars p)d n t l g h r old);pose(right:=fun r=>ArithmeticRankedCompactRows.field G(pars p)e n u z v f r new).
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply ArithmeticFusedOccurrenceCopyShiftQuery.enter|exact H].
 pose(s:=fun r=>nth r[n;t;l;Zero;u;z;Zero]Zero);eapply(ArithmeticFusedOccurrenceCopyQuerySpan.pass G Q p i j s).
 - intros h0 b;do 7(destruct h0 as [|h0];[first[exact(left 1)|exact(left 2)|exact(left 3)|exact(right 2)|exact(right 3)|apply zero]|]);lia.
 - exact E.
 - exact(ArithmeticDevelopedObservedNode.at_entry G p e n u z v f new).
 - eapply ArithmeticFusedOccurrenceCopyShiftQuery.extract;[exact(left 1)|exact(left 2)|exact(left 3)|exact q].
Qed.
Theorem retained Q P:rule(motive Q)P.
Proof.
 intros G p q d b v s u x y l r h j allowed S V F.
 pose(k:=ArithmeticRankedSubstitutionNodeData.shape b v).
 pose(graph:=and_left _ _ _ (ArithmeticLiftedPassEdges.children G(core(motive Q))p d k s x y l r h j V)).
 pose(old:=ArithmeticUniformSweepSite.checked S);pose(new:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepStructural.left _ _ _ _ _ _ _ _ _ _ _ _ F))).
 pose(head:=ArithmeticUniformSweepStructural.actual_head _ _ _ _ _ _ _ _ _ _ _ _ F).
 destruct b,v;[eapply ArithmeticFusedOccurrenceCopyCanonicalBinders.sweep;[exact S|exact F]|exact tt| |].
 all:apply imp_intro;eapply forward;[apply under;exact(fst old)|apply under;exact new|apply under;exact graph|apply under;exact head|apply here].
Qed.
End ArithmeticFusedOccurrenceCopySweepClosure.
Print Assumptions ArithmeticFusedOccurrenceCopySweepClosure.retained.
