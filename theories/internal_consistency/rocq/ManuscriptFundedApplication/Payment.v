(** The frame tape and the replay clock are paid by the source occurrence.
    A physical child of either rule gives strictness at the parent clock. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDifference ArithmeticAdditionOrder ArithmeticSuccessorDeductions
 ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticCallBounds.
From ManuscriptPassRounds Require RoundPath.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFormationHeight Require DepthView.
From ManuscriptFormationGraph Require Children CutFrames CutSpine CutAppPorts CutBranches CutPlan.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Theorem tape G mode e w T seed
 (history:derives G(CutFrames.traces mode e w T seed))(count:derives G(Le(w 5)(e 1)))
 (source:derives G(Le(e 1)(e 7)))(room:derives G(Le(it 261(e 7))(e 0))):derives G(Le T(e 0)).
Proof.
 assert(limit:derives G(Le(Succ T)(RoundPath.tape_limit(CutSpine.word e)(w 5)))).
 { destruct mode;[exact(and_left _ _ _(and_left _ _ _(and_right _ _ _ history)))|
 exact(and_left _ _ _(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ history)))))]. }
 pose(B:=CutSpine.word e).
 pose(c:=transitive _ _ _ _ count(transitive _ _ _ _ source(ArithmeticTermTowerBounds.increasing 256 G(e 7)))).
 pose(v:=fun i=>match i with 0=>B|_=>w 5 end).
 assert(fit:forall i,derives G(Le(v i)B))by(intros [|i];[apply reflexive|exact c]).
 pose(price:=ArithmeticTermTowerBounds.expression_bound (RoundPath.tape_limit(Var 0)(Var 1))G v B fit).
 exact(transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _ limit)(transitive _ _ _ _ price room)).
Qed.
Definition pred s:=ArithmeticOrderDifference.difference(Succ Zero)s.
Lemma positive G s(pos:derives G(Le(Succ Zero)s)):derives G(pred s).
Proof. exact(ArithmeticOrderDifference.total _ _ _ pos). Qed.
Theorem clock G req mode e v s c (ready:derives G(CutState.ready req mode e v s))
 (child:derives G(DepthView.below(e 3)(e 4)c(v 2))):derives G(pred s).
Proof.
 apply positive.
 eapply(Children.open_below _ _ _ _ _ _ child);intros J f h m edge measured.
 exact(transitive _ _ _ _(ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero J h))
  (transitive _ _ _ _ edge(m _ (transitive _ _ _ _ (CutAppPorts.height G mode e v)
  (and_left _ _ _(CutBranches.bounds _ _ _ _ _ _ ready)))))).
Qed.
Theorem open_clock G s Z(p:derives G(pred s))
 (use:forall J f j,mv G J f->derives J(Eq(Succ j)(rn f s))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact p|];eapply(use _ S(Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|].
 match goal with |-derives (?A::?J) _=>pose(E:=and_right _ _ _(here J A)) end.
 eapply ArithmeticEquality.transitivity;[|exact(ArithmeticEquality.symmetry _ _ _ E)].
 apply ArithmeticEquality.symmetry;eapply ArithmeticEquality.transitivity;[apply ArithmeticSuccessorDeductions.left_successor|].
 apply ArithmeticEquality.successor,ArithmeticAdditionOrder.left_zero.
Qed.
Print Assumptions tape.
Print Assumptions clock.
