(** Regularity at an original application occurrence. Both stages use the
    same bounded predicate. The 2442 levels are the allowance on the actual
    premise list in the source induction. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationOperator Require Packet Reserve Staged Application.
From ManuscriptOriginalReplay Require Clauses.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptFormationOffer Require Publish Measured.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation scope := ArithmeticScopeCarrier.scope_limit.
Lemma promote G lo hi d D T c (smaller:le G lo hi) (old:derives G(ManuscriptFormationOperator.Packet.typed lo d D T c)):
 derives G(ManuscriptFormationOperator.Packet.typed hi d D T c).
Proof.
 eapply(ManuscriptFormationOperator.Packet.read _ _ _ _ _ _ _ old);intros J f move v fits data;rewrite ManuscriptFormationOperator.Packet.moved.
 eapply ManuscriptFormationOperator.Packet.put;[intros i bound;exact(transitive _ _ _ _ (fits i bound)(move _ smaller))|exact data].
Qed.
Lemma premise G z d D T c (old:derives G(Reserve.typed z d D T c)):derives G(ManuscriptFormationOperator.Packet.typed z d D T c).
Proof.
 eapply(Reserve.read _ _ _ _ _ _ _ old);intros J f move inner room rows;rewrite ManuscriptFormationOperator.Packet.moved.
 exact(promote _ _ _ _ _ _ _ (ArithmeticScopeCarrier.carrier_bound _ _ _ room)rows).
Qed.
Theorem build G W R lo hi a p q (c:=Application.code a p q)
 (raw:derives G(model W R(Succ W)))(grow:le G W lo)(room:le G(it 2442 lo)hi)
 (node:derives G(fact R(Succ W)Tree[c;RuleGraph.label RuleGraph.application a]))
 (guard:derives G(RuleGraph.guard W R RuleGraph.application a))
 (op:derives G(Reserve.typed lo(a 0)(a 1)(binary TPi(a 4)(a 5))p))
 (arg:derives G(fact R(Succ W)Tree[q;tj(a 0)(a 1)(a 7)(a 4)])):
 derives G(Reserve.typed hi(a 0)(a 1)(a 8)c).
Proof.
 pose(small:=transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 node)grow).
 assert(fit:forall i,le G(StagePrice.inputs lo c i)lo) by (intros [|i];first[apply reflexive|exact small]).
 pose(cost:=ArithmeticTermTowerBounds.expression_bound (scope(StagePrice.cost(Var 0)(Var 1))) G (StagePrice.inputs lo c) lo fit).
 apply(Reserve.put _ _ _ _ _ _ (StagePrice.cost lo c)).
 - eapply transitive;[exact cost|]. eapply transitive;[|exact room].
   exact(ArithmeticTermTowerBounds.height_monotone _ _ Reserve.enough _ _).
 - exact(Staged.produce _ _ _ _ _ _ _ _ Clauses.covered raw grow(reflexive _ _)guard(premise _ _ _ _ _ _ op)arg).
Qed.
Definition target W R tags V H (a:env) p q i :=
 nth i [W;R;tags;V;H;a 0;a 1;a 8;Application.code a p q] Zero.
Theorem tagged G W R lo hi a p q Wf Rf tags Vf Hf
 (e:=target Wf Rf tags Vf Hf a p q)(c:=Application.code a p q)
 (raw:derives G(model W R(Succ W)))(grow:le G W lo)(room:le G(it 2442 lo)hi)
 (node:derives G(fact R(Succ W)Tree[c;RuleGraph.label RuleGraph.application a]))
 (guard:derives G(RuleGraph.guard W R RuleGraph.application a))
 (op:derives G(Reserve.typed lo(a 0)(a 1)(binary TPi(a 4)(a 5))p))
 (arg:derives G(fact R(Succ W)Tree[q;tj(a 0)(a 1)(a 7)(a 4)]))
 (dst:derives G(Publish.models e))(rw:le G hi Wf)(rv:le G hi Vf):
 derives G(Measured.result e).
Proof. exact(Publish.from_stage G e hi dst rw rv (build G W R lo hi a p q raw grow room node guard op arg)). Qed.
Print Assumptions build.
Print Assumptions tagged.
