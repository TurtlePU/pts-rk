(** Append one real binder digit using the two old field bounds shared by typing and equality children. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutAppDescent CutBranches CutFrames CutBinder CutCodomain CutSpine CutAppBase CutAppTips RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticContextInsertionSyntax ArithmeticTermTowerBounds ArithmeticCallSyntax.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation edge:=CutAppDescent.edge.
Local Abbreviation below:=CutAppDescent.below.
Local Abbreviation next_tape:=CutAppDescent.next_tape.
Local Abbreviation tip_paid:=CutAppDescent.tip_paid.
Theorem descend G mode e w tape seed n m dn dm l A A'
 (next:=below w dn dm l A A')
 (geom:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (spine:derives G(CutFrames.traces mode e w tape seed))
 (code:derives G(Le dn(e 1)))(old_ext:derives G(Le(ext(w 1)A)(e 1)))
 (nrow:derives G(row e Natural[w 0;n]))(mrow:derives G(row e Natural[w 2;m]))
 (sn:derives G(row e Natural[dn;Succ n]))(sm:derives G(row e Natural[dm;Succ m]))
 (dom:derives G(CutSpine.act_term mode e(w 5)(w 4)A A'))
 (raised:derives G(if mode then row e Shift[Zero;w 4;l] else Eq(w 4)l))
 (nb:derives G(Le n(e 7)))(mb:derives G(Le m(e 7)))
 (dmfit:derives G(Le dm(e 7)))(ctxfit:derives G(Le(ext(w 3)A')(e 7)))(donorfit:derives G(Le l(e 7))):
 derives G(CutFrames.traces mode e next(next_tape e w tape dn dm l A A')seed).
Proof.
 pose(wb:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geom))))).
 pose(cur:=CutAppTips.certified _ _ _ _ _ _ geom setup spine).
 assert(here_fit:forall i,i<5->derives G(Le(w i)(e 7))).
 { intros [|[|[|[|[|i]]]]] idx;try lia.
   1,2:eapply transitive;[|exact wb].
   all:lazymatch goal with |-derives _ (Le (?registers ?i) _)=>exact(CutAppBase.field _ _ registers i ltac:(lia)cur) end. }
 assert(fit:forall i,i<5->derives G(Le(next i)(e 7))).
 { intros [|[|[|[|[|i]]]]] idx;try lia;first[exact dmfit|exact ctxfit|exact donorfit|eapply transitive;[first[exact code|exact old_ext]|exact wb]]. }
 pose(new:=CutSpine.certify _ _ next fit code old_ext).
 pose(x0:=tip_paid _ _ w here_fit);pose(x1:=tip_paid _ _ next fit).
 set(v:=edge w n m dn dm l A A').
 assert(domain_fit:forall d a,derives G(Le(ext d a)(e 7))->derives G(Le a(e 7))).
 { intros d a h;eapply transitive;[|exact h];apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound. }
 assert(edge_fit:forall i,i<12->derives G(Le(v i)(CutSpine.word e))).
 { intros i idx;eapply transitive;[|exact(ArithmeticTermTowerBounds.increasing 256 G(e 7))].
   destruct i as [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]];try lia;unfold v,edge;cbn[nth].
   all:first[apply here_fit;lia|exact nb|exact mb|exact(fit 0 ltac:(lia))|exact dmfit|exact donorfit|
        exact(domain_fit _ _ (fit 1 ltac:(lia)))|exact(domain_fit _ _ ctxfit)]. }
 assert(append:forall orig,derives G(CutSpine.path mode e tape orig(w 5)(CutSpine.tip w))->
    derives G(CutSpine.path mode e(next_tape e w tape dn dm l A A')orig(Succ(w 5))(CutSpine.tip next))).
 { intros orig history;exact(CutBinder.descend _ mode e tape orig(w 5)v history edge_fit new x0 x1 nrow sn mrow sm dom raised). }
 destruct mode;[exact(and_intro _ _ _ (and_left _ _ _ spine)(append _ (and_right _ _ _ spine)))|].
 pose(r:=and_right _ _ _ spine);pose(h:=and_right _ _ _ r).
 exact(and_intro _ _ _ (and_left _ _ _ spine)(and_intro _ _ _ (and_left _ _ _ r)(and_intro _ _ _ (and_left _ _ _ h)(append _ (and_right _ _ _ h))))).
Qed.
Print Assumptions descend.
