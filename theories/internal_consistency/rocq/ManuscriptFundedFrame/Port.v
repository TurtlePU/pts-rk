From Stdlib Require Import List Lia.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFormationGraph Require CutAppChildren CutAppPorts CutFrames CutRequests CutBranches CutState CutCollect CutCodomain CutSpine RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticClauseRenaming ArithmeticDigitBounds ArithmeticCallBounds ArithmeticProductComparison
 ArithmeticAdditionCancellation ArithmeticMultiplicationLaws ArithmeticNumeralDeductions ArithmeticInductionSyntax
 ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Theorem port G mode e v s c j y tape
 (state:derives G(CutState.ready Frame.rel mode e v s))(setup:derives G(CutBranches.setup e))
 (same:derives G(Eq(e 5)(e 0)))(src:derives G(fact(e 2)(Succ(e 1))Tree[c;j]))
 (less:derives G(Le(e 1)(e 0)))(yt:derives G(Le y(e 0)))(tt:derives G(Le tape(e 0)))
 (frame:derives G(CutRequests.match_frame Frame.rel mode e tape j y(v 6))):
 CutBranches.port G Frame.rel mode e v c j y.
Proof.
 pose(bounds:=CutBranches.bounds _ _ _ _ _ _ state);pose(cap:=CutBranches.cap_width _ _ setup).
 pose(depth:=transitive _ _ _ _ (CutAppPorts.height _ _ _ _) (transitive _ _ _ _ (and_left _ _ _ bounds)(transitive _ _ _ _ (and_right _ _ _ bounds)cap))).
 pose(seed:=CutBranches.seed _ _ _ _ _ _ state);pose(physical:=and_left _ _ _(and_right _ _ _ seed)).
 pose(kb:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G(v 7)(if mode then Mul(CutState.rate e)(v 2) else v 2))
  (transitive _ _ _ _ (and_left _ _ _ bounds)(transitive _ _ _ _ (and_right _ _ _ bounds)cap))).
 intros J f h m edge measured Z use.
 rewrite <-(ArithmeticInductionSyntax.rename_identity Z);apply(use J id (rn f tape)).
 - intros F d;rewrite ArithmeticInductionSyntax.rename_identity;exact d.
 - intros [|[|[|[|[|[|[|[|i]]]]]]]] idx;try lia;unfold CutRequests.fields,act;cbn[nth].
   all:repeat rewrite ArithmeticClauseRenaming.term_identity.
   3:eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact edge|exact(m _ (right_equality _ _ _ _ same depth))].
   all:first[exact(m _ yt)|exact(m _ tt)|exact(m _ (right_equality _ _ _ _ same kb))|
      exact(m _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 src)less))|
      exact(m _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 src)less))|
      exact(m _ (right_equality _ _ _ _ same(Workspace.field _ _ _ _ _ 0 physical)))|
      exact(m _ (right_equality _ _ _ _ same(Workspace.field _ _ _ _ _ 1 physical)))].
 - unfold CutRequests.match_frame;change (act id (act f e)) with (fun i=>rn id (rn f(e i)));repeat rewrite ArithmeticClauseRenaming.term_identity.
   pose proof(m _ frame)as fr;unfold CutRequests.match_frame in fr;rewrite RoundLogic.call_ren in fr;rewrite (RoundLogic.call_ext _ _ _ (act f e));[exact fr|intro i;apply ArithmeticClauseRenaming.term_identity].
Qed.
Lemma child G mode e v s c w tape t A u B m
 (state:derives G(CutState.ready Frame.rel mode e v s))(setup:derives G(CutBranches.setup e))
 (same:derives G(Eq(e 5)(e 0)))(less:derives G(Le(e 1)(e 0)))
 (prefix:derives G(CutFrames.traces mode e w tape(v 6)))
 (room:forall i,i<13->derives G(Le(w i)(e 0)))
 (src:derives G(fact(e 2)(Succ(e 1))Tree[c;tj(w 0)(w 1)t A]))
 (out:derives G(Le(tj(w 2)(w 3)u B)(e 0)))(fits:derives G(Le tape(e 0)))
 (subject:derives G(CutSpine.act_term mode e(w 5)(w 4)t u))(classifier:derives G(CutSpine.act_term mode e(w 5)(w 4)A B))
 (num:derives G(fact(e 6)(Succ(e 5))Natural[w 2;m]))(ctx:derives G(fact(e 6)(Succ(e 5))Context[m;w 3])):
 CutBranches.port G Frame.rel mode e v c(tj(w 0)(w 1)t A)(tj(w 2)(w 3)u B).
Proof.
 pose(orig:=CutAppChildren.label_bound _ _ _ _ _ _ (transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 src)less)).
 pose(dst:=CutAppChildren.label_bound _ _ _ _ _ _ out).
 apply(port _ _ _ _ _ _ _ _ _ state setup same src less out fits).
 eapply(Frame.request G mode e(CutAppPorts.terms w t A u B)tape _ _ (v 6)m).
 - intros i hi;do 13(destruct i as [|i];[apply room;lia|]).
   destruct i as [|[|[|[|[|[|i]]]]]];try lia;first[exact(fst orig)|exact(snd orig)|exact(fst dst)|exact(snd dst)|apply zero].
 - destruct mode;exact prefix.
 - apply or_right,or_left;repeat first[exact subject|exact classifier|apply eq_reflexivity|apply and_intro].
 - exact num.
 - exact ctx.
Qed.
Print Assumptions child.
