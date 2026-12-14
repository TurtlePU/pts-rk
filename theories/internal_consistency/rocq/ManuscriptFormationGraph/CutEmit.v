(** Replay a primitive original rule at a common allowance. The caller supplies
    syntax guards; recursive answers supply all physical proof digits. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptFormationGraph Require CutState CutCollect RuleGraph MeasuredGraft GraftBudget.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticCallBounds ArithmeticTypedSourceApplicationRules
 ArithmeticSourceTreeInduction ArithmeticDigitSubstitution ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Theorem replay G e k a t s
 (tables:derives G(CutCollect.available e))(fits:Workspace.small G a(e 7))
 (below:derives G(Le(Succ t)s))(cap:derives G(Le s(e 8)))
 (guards:derives G(RuleGraph.guard(e 5)(e 6)k a))(checks:derives G(RuleGraph.tests k a))
 (answers:CutCollect.occur G e t(RuleGraph.kids k a)):
 derives G(CutState.answer e(RuleGraph.label k a)s).
Proof.
 pose(rr:=and_left _ _ _ tables). pose(fu:=and_right _ _ _(and_right _ _ _ tables)).
 pose(rule:=RuleGraph.rule _ _ _ _ _ _ rr fits(and_left _ _ _ fu) guards checks).
 pose(bound:=Workspace.pay _ _ _ _ (RuleGraph.head_height k) fits).
 rewrite RuleGraph.head_sub in bound.
 eapply(CutCollect.collect_n _ _ (Nat.le_refl _) _ _ _ _ answers).
 intros J f ps move len cost children depths;rewrite CutState.answer_ren.
 pose proof(move _ tables)as F;rewrite CutCollect.available_ren in F.
 pose proof(move _ rule)as R;rewrite fact_rename in R;cbn[map]in R;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in R.
 pose proof(move _ bound)as B;cbn[rename_formula]in B;rewrite ArithmeticCallSyntax.invoke_rename in B;cbn[map]in B;
 rewrite ArithmeticTypedSourceApplicationRules.codes_rename in B.
 pose(c:=and_right _ _ _(and_right _ _ _(and_right _ _ _ F))).
 pose(widths:=and_right _ _ _ c).
 pose(less:=transitive _ _ _ _ (move _ below)(move _ cap)).
 destruct(MeasuredGraft.fixed J _ _ _ _ (and_left _ _ _ widths) less (and_right _ _ _ widths))as [room height].
 assert(arity:length ps<=4)by(rewrite len;unfold RuleGraph.kids;rewrite length_map;destruct k;cbn;lia).
 pose(node:=MeasuredGraft.node J _ _ _ _ _ (rn f t) (rn f(RuleGraph.label k a)) (rn f(RuleGraph.key k a)) ps (map(rn f)(RuleGraph.kids k a)) (and_left _ _ _ F)(and_left _ _ _(and_right _ _ _ F)) room
  (and_left _ _ _ c) height arity).
 eapply(CutState.put J (act f e) _ _ _ (Succ(rn f t)));[|exact(move _ below)|exact(transitive _ _ _ _ (move _ cap)(and_left _ _ _ widths))].
 apply node;[| | |exact R|exact cost|exact children|exact depths].
 all:eapply transitive;[|exact B];first[exact(ArithmeticCallBounds.call_field J Rule [rn f(RuleGraph.key k a);rn f(RuleGraph.label k a);codes(map(rn f)(RuleGraph.kids k a))] 1)|exact(ArithmeticCallBounds.call_field J Rule [rn f(RuleGraph.key k a);rn f(RuleGraph.label k a);codes(map(rn f)(RuleGraph.kids k a))] 0)|exact(ArithmeticCallBounds.call_field J Rule [rn f(RuleGraph.key k a);rn f(RuleGraph.label k a);codes(map(rn f)(RuleGraph.kids k a))] 2)].
Qed.
Print Assumptions replay.
