(** The beta family and beta body use one newly appended digit, including in
    the weakening of the single donor. Its old fields come from a real child. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutBranches CutFrames CutBinder CutCodomain CutSpine CutAppBase CutAppTips RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticContextInsertionSyntax ArithmeticTermTowerBounds ArithmeticCallSyntax.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Definition edge(w:env)n m dn dm l A A':env:=fun i=>nth i[w 0;w 1;w 2;w 3;w 4;n;m;dn;dm;l;A;A']Zero.
Definition below(w:env)dn dm l A A':env:=fun i=>match i with
 |0=>dn|1=>ext(w 1)A|2=>dm|3=>ext(w 3)A'|4=>l|5=>Succ(w 5)|_=>w i end.
Definition next_tape e w tape dn dm l A A':=CutBinder.append e tape(w 5)(CutSpine.tip(below w dn dm l A A')).
Lemma tip_paid G e w (h:forall i,i<5->derives G(Le(w i)(e 7))):derives G(Le(CutSpine.tip w)(CutSpine.word e)).
Proof.
 set(s:=fun i=>nth i[w 0;w 1;w 2;w 3;w 4]Zero).
 assert(fit:Workspace.small G s(e 7)).
 { intros [|[|[|[|[|i]]]]];unfold s;cbn[nth];try(apply h;lia);destruct i;apply zero. }
 pose(p:=Workspace.pay G(CutSpine.tip Var)s _ ltac:(vm_compute;lia)fit).
 unfold CutSpine.tip,CutSpine.state in p;rewrite RuleGraph.list_sub in p;exact p.
Qed.
Theorem descend G mode e w tape seed n m dn dm l A A' p x T
 (next:=below w dn dm l A A')
 (geom:derives G(CutFrames.geometry e))(setup:derives G(CutBranches.setup e))
 (spine:derives G(CutFrames.traces mode e w tape seed))
 (child:derives G(fact(e 2)(Succ(e 1))Tree[p;tj dn(ext(w 1)A)x T]))
 (nrow:derives G(row e Natural[w 0;n]))(mrow:derives G(row e Natural[w 2;m]))
 (sn:derives G(row e Natural[dn;Succ n]))(sm:derives G(row e Natural[dm;Succ m]))
 (dom:derives G(CutSpine.act_term mode e(w 5)(w 4)A A'))
 (raised:derives G(if mode then row e Shift[Zero;w 4;l] else Eq(w 4)l))
 (nb:derives G(Le n(e 7)))(mb:derives G(Le m(e 7)))
 (dmfit:derives G(Le dm(e 7)))(ctxfit:derives G(Le(ext(w 3)A')(e 7)))(donorfit:derives G(Le l(e 7))):
 derives G(CutFrames.traces mode e next(next_tape e w tape dn dm l A A')seed).
Proof.
 pose(bounds:=CutCodomain.label_fields _ _ _ _ _ _ _ _ child).
 pose(wb:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geom))))).
 pose(cur:=CutAppTips.certified _ _ _ _ _ _ geom setup spine).
 assert(here_fit:forall i,i<5->derives G(Le(w i)(e 7))).
 { intros [|[|[|[|[|i]]]]] idx;try lia.
   1,2:eapply transitive;[|exact wb].
   all:lazymatch goal with |-derives _ (Le (?registers ?i) _)=>exact(CutAppBase.field _ _ registers i ltac:(lia)cur) end. }
 assert(fit:forall i,i<5->derives G(Le(next i)(e 7))).
 { intros [|[|[|[|[|i]]]]] idx;try lia;first[exact dmfit|exact ctxfit|exact donorfit|eapply transitive;[first[exact(fst(fst bounds))|exact(snd(fst bounds))]|exact wb]]. }
 pose(new:=CutSpine.certify _ _ next fit(fst(fst bounds))(snd(fst bounds))).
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
