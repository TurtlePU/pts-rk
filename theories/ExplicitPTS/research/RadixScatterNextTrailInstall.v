From PTSrk.ExplicitPTS.research Require RadixGuarded.
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortGraft RAMPortInjection RAMPortExposure.
From PTSrk.ExplicitPTS.research Require Import RadixReplyTraversal RadixOpenPorts.
From PTSrk.ExplicitPTS.research Require RadixScatterNextParallel RadixScatterNextOpen RadixScatterNextAtlasCopy.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module P:=RadixScatterNextParallel. Module C:=RadixScatterNextAtlasCopy.
Section Clone.
Context {T:Set}(i:C.symbol->T)(p:T->bool)(t:T->T->option(graph@{Set Set Set Set} T nat))(pol:forall x,p(i x)=C.positive x)(incl:forall a b g,C.table a b=Some g->t(i a)(i b)=Some(place i g)).
Local Abbreviation data:=(fun q=>lit i(C.target q)).
Local Abbreviation cmd:=(fun q=>form i(C.op q)).
Local Abbreviation ret:=(fun r=>lit i(C.result r)).
Local Abbreviation first:=(fun k=>form i(C.first k)).
Local Abbreviation second:=(fun k r=>form i(C.second k r)).
Theorem duplicate {A:Set} v(o:term T A):exists d,P.trail p t(equation(C.object i v)(node(i(C.Ctl C.Copy))[o]))d(C.fee v)
 (equation(node(i(C.Ctl C.Doubled))[C.object i v;C.object i v])o)/\d<=C.depth v.
Proof. destruct(C.copy_cost v)as[d[Run D]];exists d;split;[|exact D];refine(@RadixGuarded.traversal _ _ _ _ p t data cmd ret first second C.action_on C.merge _ _ _ A (Job(C.Clone v)) d (C.fee v) v o Run).
 - intros B q out;pose proof(@C.entry unit q(var tt))as E;pose proof(C.enabled q)as W;destruct(advance C.action_on q)as[u k];cbn [snd]in W;subst.
   pose proof(@RadixScatterNextOpen.unary_stage _ _ i C.positive p C.table t pol incl unit B (fun _=>out)_ _ _ E)as G.
   change(stage p t(graft i(fun _:unit=>out)(draw C.target C.op C.result C.first C.second(Job q)(var tt)))1(graft i(fun _:unit=>out)(draw C.target C.op C.result C.first C.second u(var tt))))in G;now rewrite !RadixScatterNextOpen.graft_draw in G.
 - intros B k y r out;set (from:=fun b:bool=>if b then r else out).
   assert(L:encounter C.positive C.table(@material _ bool(C.result y))(agent(C.first k)[var true;var false])=Some(equation(var true)(agent(C.second k y)[var false])))by(destruct k;reflexivity).
   pose proof(@RadixScatterNextOpen.graft_hit _ _ i C.positive p C.table t pol incl bool B from _ _ _ L)as E.
   cbn [graft place sub_graph]in E;rewrite !lit_term,!form_term,!sub_agent,sub_material in E;exact E.
 - intros B k a r out;set(from:=fun _:unit=>out).
   assert(L:encounter C.positive C.table(@material _ unit(C.result r))(agent(C.second k a)[var tt])=Some(draw C.target C.op C.result C.first C.second(Returned(C.merge k a r))(var tt)))by(destruct k;reflexivity).
   pose proof(@RadixScatterNextOpen.graft_hit _ _ i C.positive p C.table t pol incl unit B from _ _ _ L)as E.
   rewrite RadixScatterNextOpen.graft_draw,lit_term,form_term,sub_agent,sub_material in E;exact E. Qed.
End Clone.

Print Assumptions duplicate.
