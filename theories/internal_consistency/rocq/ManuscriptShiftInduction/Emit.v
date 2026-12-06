From Stdlib Require Import Lists.List Lia Arith.PeanoNat.
From ManuscriptFormationGraph Require CutState CutCollect CutRequests CutBranches CutPlan CutWalk CutClause RuleGraph MeasuredGraft GraftBudget Children.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Dispatch Inputs.
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticInductionSyntax ArithmeticTypedSourceApplicationRules ArithmeticSourceStageSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
From ManuscriptShiftInduction Require Selected Slots.
Local Abbreviation key:=RuleGraph.digit.
Local Abbreviation lab:=RuleGraph.label.
Local Abbreviation kids:=RuleGraph.kids.
Local Abbreviation slot:=CutPlan.at_slot.
Definition children G K e op a b ps qs:=Slots.links G K e(slot ps)(slot(kids op a))qs(kids op b).
Definition node G K e op a b ps qs:=derives G(Selected.link K e(key op a ps)(lab op a)(key op b qs)(lab op b)).
Definition seal G K (e:env) op a b ps:=forall J f qs,mv G J f->
 length qs=length(kids op(act f b))->
 children J K(act f e)op(act f a)(act f b)(map(rn f)ps)qs->
 MeasuredGraft.written J(rn f(e 5))(rn f(e 6))qs(kids op(act f b))->
 derives J(fact(rn f(e 6))(Succ(rn f(e 5)))Tree[key op(act f b)qs;lab op(act f b)])->
 node J K(act f e)op(act f a)(act f b)(map(rn f)ps)qs.

Lemma digit_ren op a ps f:rn f(key op a ps)=key op(act f a)(map(rn f)ps).
Proof. unfold RuleGraph.digit,MeasuredGraft.digit,GraftBudget.node;rewrite !ArithmeticCallSyntax.pair_rename,
 CutClause.key_ren,CutClause.label_ren,ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.

Theorem write G K e op a b ps t s
 (tables:derives G(CutCollect.available e))(fits:Workspace.small G b(e 7))
 (below:le G(Succ t)s)(cap:le G s(e 8))
 (guards:derives G(RuleGraph.guard(e 5)(e 6)op b))(checks:derives G(RuleGraph.tests op b))
 (answers:Slots.occur G K e t(slot ps)(slot(kids op a))(kids op b))
 (observe:seal G K e op a b ps):
 derives G(Selected.answer K e(key op a ps)(lab op a)(lab op b)s).
Proof.
 eapply(Slots.collect _ _ (Nat.le_refl _) _ _ _ _ _ _ _ answers).
 intros J f qs m len cost trees heights links;rewrite Selected.moved,digit_ren,!CutClause.label_ren.
 pose proof(m _ tables)as F;rewrite CutCollect.available_ren in F.
 pose(raw:=and_left _ _ _ F);pose(dim:=and_left _ _ _(and_right _ _ _ F));pose(C:=and_right _ _ _(and_right _ _ _ F)).
 pose(widths:=and_right _ _ _ C). pose(less:=transitive _ _ _ _ (m _ below)(m _ cap)).
 destruct(MeasuredGraft.fixed J _ _ _ _ (and_left _ _ _(and_right _ _ _ widths))less(and_right _ _ _(and_right _ _ _ widths)))as [room height].
 pose proof(m _ guards)as rows;unfold RuleGraph.guard in rows;rewrite CutWalk.values_ren in rows.
 pose proof(m _ checks)as test;unfold RuleGraph.tests in test;rewrite ArithmeticFormulaActions.rename_subst_formula in test.
 rewrite CutClause.kids_ren in trees,links. assert(len':length qs=length(kids op(act f b)))by(rewrite <-CutClause.kids_ren,length_map;exact len).
 pose(new:=RuleGraph.construct J(rn f(e 7))(rn f(e 5))(rn f(e 6))(rn f(e 3))(rn f(e 4))op(act f b)(rn f t)qs raw dim
  (fun i=>m _ (fits i))(and_left _ _ _ C)room(and_left _ _ _ widths)height rows test len' cost trees heights).
 apply(Selected.put _ _ _ _ _ _ _ (key op(act f b)qs)(Succ(rn f t))new(m _ below)(transitive _ _ _ _ (m _ cap)(and_left _ _ _(and_right _ _ _ widths)))).
 apply(observe J f qs m len');[|exact trees|exact(and_left _ _ _(and_right _ _ _ new))].
 intros i y mem;pose proof(links i y mem)as h;unfold act at 2 3 in h;cbv beta in h;rewrite !CutPlan.slot_ren,CutClause.kids_ren in h;exact h.
Qed.

Lemma link_eq G K e c j p y c' j' y' (ec:derives G(Eq c c'))(ej:derives G(Eq j j'))(ey:derives G(Eq y y'))
 (old:derives G(Selected.link K e c j p y)):derives G(Selected.link K e c' j' p y').
Proof.
 pose(A:=eq_subst G c c'(Selected.link K(act S e)(Var 0)(shift_term j)(shift_term p)(shift_term y))).
 pose(B:=eq_subst G j j'(Selected.link K(act S e)(shift_term c')(Var 0)(shift_term p)(shift_term y))).
 pose(C:=eq_subst G y y'(Selected.link K(act S e)(shift_term c')(shift_term j')(shift_term p)(Var 0))).
 unfold inst in A,B,C;rewrite !Selected.link_sub,!ArithmeticEquality.instantiate_shift_term in A,B,C.
 assert(env:forall t i,RoundLogic.mapped(st(replace_zero t))(act S e)i=e i)by(intros;apply ArithmeticEquality.instantiate_shift_term).
 assert(ext:forall b c0 j0 p0 y0,Selected.link K(RoundLogic.mapped(st(replace_zero b))(act S e))c0 j0 p0 y0=Selected.link K e c0 j0 p0 y0)
  by(intros;unfold Selected.link;f_equal;apply RoundLogic.call_ext,env).
 repeat rewrite ext in A,B,C;exact(C ey(B ej(A ec old))).
Qed.

Lemma retarget G K e c j y c' j' y' s (ec:derives G(Eq c c'))(ej:derives G(Eq j j'))(ey:derives G(Eq y y'))
 (room:le G s(e 5))(old:derives G(Selected.answer K e c j y s)):derives G(Selected.answer K e c' j' y' s).
Proof.
 eapply(Selected.read _ _ _ _ _ _ _ _ old);intros J f p h m row paid link;rewrite Selected.moved.
 exact(Selected.put _ _ _ _ _ _ _ p h(CutRequests.relabel _ _ _ _ _ _ (m _ ey)row)paid(m _ room)
 (link_eq _ _ _ _ _ _ _ _ _ _ (m _ ec)(m _ ej)(m _ ey)link)).
Qed.
