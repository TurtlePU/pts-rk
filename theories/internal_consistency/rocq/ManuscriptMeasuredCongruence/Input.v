From Stdlib Require Import List.
From SourceInduction Require Assembler PacketSchedule.
From ManuscriptMeasuredCongruence Require Rows.
From ManuscriptFormationEquality Require Joint.
From ManuscriptMeasuredRules Require Ports Physical.
From ManuscriptFormationGraph Require CutClause RuleGraph.
From ManuscriptShiftInduction Require Emit.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term.
Local Abbreviation node:=RuleGraph.application_eq.
Definition root a p r:=RuleGraph.digit node a[p;r].
Definition result out a p r:=PacketSchedule.packet Joint.joint out(root a p r)(RuleGraph.label node a).
Record data G W R lo out a p r:Type:=Data {
 raw:derives G(model W R(Succ W));
 tree:derives G(fact R(Succ W)Tree[root a p r;RuleGraph.label node a]);
 guard:derives G(Rows.src W R a);ticket:derives G(Ports.ticket W R lo out node a[p;r])
}.
Arguments raw {_ _ _ _ _ _ _ _} _.
Arguments tree {_ _ _ _ _ _ _ _} _.
Arguments guard {_ _ _ _ _ _ _ _} _.
Arguments ticket {_ _ _ _ _ _ _ _} _.
Lemma result_ren out a p r f:rename_formula f(result out a p r)=result(rn f out)(act f a)(rn f p)(rn f r).
Proof. unfold result,root;rewrite PacketSchedule.packet_ren,Emit.digit_ren,CutClause.label_ren;reflexivity. Qed.
Lemma move G J f W R lo out a p r (m:mv G J f)(D:data G W R lo out a p r):
 data J(rn f W)(rn f R)(rn f lo)(rn f out)(act f a)(rn f p)(rn f r).
Proof.
 constructor.
 - pose proof(m _ (raw D))as t;rewrite model_rename in t;exact t.
 - pose proof(m _ (tree D))as t;unfold root in *;rewrite fact_rename in t;cbn [map]in t;
   rewrite Emit.digit_ren,CutClause.label_ren in t;exact t.
 - unfold Rows.src;rewrite <-Physical.guards;exact(m _ (guard D)).
 - pose proof(m _ (ticket D))as h;unfold Ports.ticket in h|-*;rewrite Assembler.ticket_ren,CutClause.kids_ren,ArithmeticTypedSourceApplicationRules.codes_rename in h;exact h.
Qed.
