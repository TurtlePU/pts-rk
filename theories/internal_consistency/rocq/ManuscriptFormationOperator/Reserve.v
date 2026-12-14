(** The parent digit has room for source-grade recovery on every raw
    carrier in the packet, including the actual rule-6 replay board. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationOperator Require Packet Staged Application.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptFundedReplay Require Dispatch.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
From SourceInduction Require SourceLengths.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTowerSyntax ArithmeticBoundedDigits
 ArithmeticTowerFixedIteration ArithmeticSourceWindowBudget ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation scope:=ArithmeticScopeCarrier.scope_limit.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pos:=(SourceLengths.index 814).
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition data z d D T c inner:=And(Le(scope inner)z)(Packet.typed inner d D T c).
Definition template:=data(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 0).
Definition typed z d D T c:=RoundLogic.locals 1 z template[z;d;D;T;c](fun _=>Zero).
Lemma body z d D T c w:RoundLogic.call template(RoundLogic.front 1 w++[z;d;D;T;c])(fun _=>Zero)=data z d D T c(w 0).
Proof. unfold RoundLogic.call,template,data;cbn [subst_formula];rewrite ArithmeticScopeCarrier.scope_limit_subst,Packet.applied;reflexivity. Qed.
Lemma bounded_typed z d D T c:bounded(typed z d D T c).
Proof. apply RoundLogic.locals_bounded,bounded_and;[constructor|apply Packet.bounded_typed]. Qed.
Lemma moved z d D T c f:rename_formula f(typed z d D T c)=typed(rn f z)(rn f d)(rn f D)(rn f T)(rn f c).
Proof. unfold typed;rewrite RoundLogic.locals_ren;reflexivity. Qed.
Lemma applied z d D T c s:subst_formula s(typed z d D T c)=typed(subst_term s z)(subst_term s d)(subst_term s D)(subst_term s T)(subst_term s c).
Proof. unfold typed;rewrite RoundLogic.locals_sub;reflexivity. Qed.
Lemma put G z d D T c inner (room:le G(scope inner)z)(packet:derives G(Packet.typed inner d D T c)):
 derives G(typed z d D T c).
Proof. eapply(RoundLogic.introduce G 1 _ _ _ _ (fun _=>inner)).
 - intros;exact(ArithmeticScopeCarrier.carrier_bound _ _ _ room).
 - rewrite body;exact(and_intro _ _ _ room packet).
Qed.
Theorem read G z d D T c Z (old:derives G(typed z d D T c))
 (use:forall J f,mv G J f->forall inner,le J(scope inner)(rn f z)->
 derives J(Packet.typed inner(rn f d)(rn f D)(rn f T)(rn f c))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate _ 1 _ _ _ _ _ old);intros J f m w fits rows.
 cbn [map] in rows;rewrite body in rows;exact(use _ _ m (w 0)(and_left _ _ _ rows)(and_right _ _ _ rows)).
Qed.
Definition levels:=ArithmeticTermTowerBounds.height(scope(StagePrice.cost(Var 0)(Var 1))).
Eval vm_compute in levels.
Lemma enough:levels<=2442.
Proof. vm_compute;lia. Qed.
Theorem at_three G h M b T start li lj x y W c (seg:derives G(ArithmeticTowerSyntax.segment h M b T))
 (gap:le G(Succ(Succ(Succ li)))lj)(last:le G(pos start lj)h)
 (child:derives G(digit T b(pos start li)x))(parent:derives G(digit T b(pos start lj)y))
 (wire:le G W x)(cap:le G c x):le G(scope(StagePrice.cost W c))y.
Proof.
 assert(fit:forall i,le G(StagePrice.inputs W c i)x)by(intros [|i];first[exact wire|exact cap]).
 pose(fee:=ArithmeticTermTowerBounds.expression_bound (scope(StagePrice.cost(Var 0)(Var 1)))G(StagePrice.inputs W c)x fit).
 eapply transitive;[exact fee|];eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone levels 2442 enough)|].
 pose(f:=fun p q (r:le G(Succ p)q)=>SourceLengths.block_room 814 G start p q r).
 eapply(ArithmeticSourceWindowBudget.repeated 2442 _ _ _ _ _ _ _ _ _ seg);[|exact last|exact child|exact parent].
 change(ArithmeticTowerFixedIteration.advance 2442(pos start li))with
  (ArithmeticTowerFixedIteration.advance 814(ArithmeticTowerFixedIteration.advance 814(ArithmeticTowerFixedIteration.advance 814(pos start li)))).
 eapply transitive;[|exact(f _ _ gap)]. eapply transitive;[|apply StagePrice.advance_mono;exact(f _ _ (reflexive G(Succ(Succ li))))].
 do 2 apply StagePrice.advance_mono;exact(f _ _ (reflexive G(Succ li))).
Qed.
Theorem application G W0 R0 W z a p q h M b T start li lj (c:=Application.code a p q)
 (rest:Dispatch.remaining)(src:derives G(model W0 R0(Succ W0)))(old:le G W0 W)
 (seg:derives G(ArithmeticTowerSyntax.segment h M b T))(gap:le G(Succ(Succ(Succ li)))lj)(last:le G(pos start lj)h)
 (lower:derives G(digit T b(pos start li)W))(upper:derives G(digit T b(pos start lj)z))
 (parent:derives G(fact R0(Succ W0)Tree[c;RuleGraph.label RuleGraph.application a]))
 (guard:derives G(RuleGraph.guard W0 R0 RuleGraph.application a))
 (op:derives G(Packet.typed W(a 0)(a 1)(binary TPi(a 4)(a 5))p))
 (arg:derives G(fact R0(Succ W0)Tree[q;tj(a 0)(a 1)(a 7)(a 4)])):derives G(typed z(a 0)(a 1)(a 8)c).
Proof.
 apply(put _ _ _ _ _ _ (StagePrice.cost W c)).
 - apply(at_three _ _ _ _ _ _ _ _ _ _ _ _ seg gap last lower upper(reflexive _ _)).
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 parent)old).
 - exact(Staged.produce _ _ _ _ _ _ _ _ rest src old(reflexive _ _)guard op arg).
Qed.
Print Assumptions read.
Print Assumptions application.
