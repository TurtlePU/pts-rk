(** Eleven original rule instances share a single depth table. The longest
    branch passes through the context, sort, lambda and fixed-function proof. *)
From Stdlib Require Import List Lia.
From ManuscriptEqualityFamily Require Plan.
From ManuscriptFormationGraph Require CutEmit CutState CutCollect RuleGraph MeasuredRow.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ans G e j h:=(derives G(CutState.answer e j h)).
Fixpoint height (i:nat) h:=match i with O=>h|S j=>Succ(height j h)end.
Lemma levels G i j h (a:i<=j):le G(height i h)(height j h).
Proof. revert i a;induction j;intros [|i] a;cbn [height];try lia;try apply reflexive.
 - apply successor_right,(IHj 0);lia.
 - apply ArithmeticSuccessorDeductions.successor_monotone,IHj;lia. Qed.
Definition domain(v:env):=tj(v 0)(v 1)(v 4)(unary TSort(v 10)).
Definition body(v:env):=tj(v 3)(binary GExtend(v 1)(v 4))(v 5)(unary TSort(v 12)).
Definition typed(v:env)u:=tj(v 0)(v 1)u(v 4).
Definition arg(v:env):=ej(v 0)(v 1)(v 6)(v 7)(v 4).
Definition result(v:env):=ej(v 0)(v 1)(v 9)(v 8)(unary TSort(v 12)).
Lemma widen G e j h t (model:derives G(CutCollect.available e))(row:ans G e j h)
 (size:le G h t)(room:le G t(e 8)):ans G e j t.
Proof.
 pose(fit:=transitive _ _ _ _ room(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ model)))))).
 eapply(CutState.take _ _ _ _ _ row);intros J f p k m stored paid;rewrite CutState.answer_ren.
 exact(CutState.put _ _ _ _ _ _ stored(transitive _ _ _ _ paid(m _ size))(m _ fit)).
Qed.
Definition guards G(e v:env):=forall s,derives G(RuleGraph.guard(e 5)(e 6)(Plan.op s)(Plan.regs s v)).
Lemma write G e v W h s (bank:derives G(CutCollect.available e))(small:Workspace.small G v W)
 (space:le G(Workspace.price W)(e 7))(rooms:guards G e v)(cap:le G(Succ h)(e 8))
 (children:CutCollect.occur G e h(Plan.kids s v)):ans G e(Plan.label s v)(Succ h).
Proof.
 refine(CutEmit.replay _ _ _ _ _ _ bank _ (reflexive _ _) cap(rooms s) _ children).
 - intro i;exact(transitive _ _ _ _ (Plan.fits _ _ _ s small i) space).
 - destruct s;apply eq_reflexivity.
Qed.
Lemma nil_rows G e h:CutCollect.occur G e h [].
Proof. intros [|i] j bad;discriminate. Qed.
Lemma cons_rows G e h j js (first:ans G e j h)(rest:CutCollect.occur G e h js):CutCollect.occur G e h(j::js).
Proof. intros [|i] y hit;[injection hit as <-;exact first|exact(rest i y hit)]. Qed.

Theorem run G e v W h (bank:derives G(CutCollect.available e))(small:Workspace.small G v W)
 (space:le G(Workspace.price W)(e 7))(rooms:guards G e v)(cap:le G(height 7 h)(e 8))
 (A:ans G e(domain v)h)(B:ans G e(body v)h)
 (u:ans G e(typed v(v 6))h)(u':ans G e(typed v(v 7))h)(eqn:ans G e(arg v)h):
 ans G e(result v)(height 7 h).
Proof.
 assert(window:forall i,i<=7->le G(height i h)(e 8))by(intros;eapply transitive;[apply levels;eassumption|exact cap]).
 assert(carry:forall i j t,i<=j->j<=7->ans G e t(height i h)->ans G e t(height j h)).
 { intros i j t ij j7 old;exact(widen _ _ _ _ _ bank old(levels _ _ _ _ ij)(window _ j7)). }
 pose(node:=fun s i (valid:S i<=7)=>write G e v W(height i h)s bank small space rooms(window _ valid)).
 Local Ltac children xs:=repeat first[apply nil_rows|apply cons_rows;[solve[xs]|]].
 pose(ctx:=node Plan.context 0 ltac:(lia) ltac:(children ltac:(exact A))).
 pose(sort:=node Plan.universe 1 ltac:(lia) ltac:(children ltac:(exact ctx))).
 pose(fn:=node Plan.function 2 ltac:(lia) ltac:(children ltac:(first[exact sort|exact(carry 0 2 _ ltac:(lia) ltac:(lia) A)|exact(carry 0 2 _ ltac:(lia) ltac:(lia) B)]))).
 pose(refl:=node Plan.fixed_function 3 ltac:(lia) ltac:(children ltac:(exact fn))).
 pose(rev:=node Plan.reverse_argument 0 ltac:(lia) ltac:(children ltac:(exact eqn))).
 pose(mid:=node Plan.congruence 4 ltac:(lia) ltac:(children ltac:(first[exact refl|exact(carry 1 4 _ ltac:(lia) ltac:(lia) rev)]))).
 assert(beta:forall new:bool,ans G e(Plan.label(if new then Plan.contract_new else Plan.contract_old)v)(height 3 h)).
 { intros [|];apply(node _ 2 ltac:(lia));children ltac:(first[exact sort|
   exact(carry 0 2 _ ltac:(lia) ltac:(lia) A)|exact(carry 0 2 _ ltac:(lia) ltac:(lia) B)|
   exact(carry 0 2 _ ltac:(lia) ltac:(lia) u)|exact(carry 0 2 _ ltac:(lia) ltac:(lia) u')]). }
 pose(new_beta:=beta true).
 pose(old_beta:=beta false).
 pose(back:=node Plan.reverse_new 3 ltac:(lia) ltac:(children ltac:(exact new_beta))).
 pose(join:=node Plan.to_old_redex 5 ltac:(lia) ltac:(children ltac:(first[exact mid|exact(carry 4 5 _ ltac:(lia) ltac:(lia) back)]))).
 apply(node Plan.to_old_value 6 ltac:(lia));children ltac:(first[exact join|exact(carry 3 6 _ ltac:(lia) ltac:(lia) old_beta)]).
Qed.
Print Assumptions run.
