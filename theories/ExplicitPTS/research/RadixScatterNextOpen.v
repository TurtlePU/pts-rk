From PTSrk.ExplicitPTS.research Require RadixGuarded.
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixReplyTraversal RadixOpenPorts.
From PTSrk.ExplicitPTS.research Require RadixScatterNext RadixRankPorts RadixRankBits.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Open.
Context {S T:Set}(i:S->T)(ps:S->bool)(pt:T->bool)
(st:S->S->option(graph@{Set Set Set Set} S nat))(tt:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (polar:forall s,pt(i s)=ps s)
 (active:forall p n g,st p n=Some g ->tt(i p)(i n)=Some(place i g)).
Lemma relabel_hit {A:Set}(x y:term S A) g:encounter ps st x y=Some g->
 encounter pt tt(rename i x)(rename i y)=Some(place i g).
Proof.
 destruct x as [a|p xs],y as [b|n ys];try discriminate;cbn [rename encounter];rewrite !polar;
 destruct(ps p),(ps n);try discriminate;destruct(st _ _)eqn:E;try discriminate;
 intros H;injection H as <-;rewrite (active E);cbn [option_map];rewrite <-map_app;f_equal;apply (host_load i (node p xs)).
Qed.
Lemma graft_hit {A B:Set}(f:A->term T B)(x y:term S A)g:
 encounter ps st x y=Some g ->
 encounter pt tt(sub_term f(rename i x))(sub_term f(rename i y))=Some(graft i f g).
Proof.
 intros E;pose proof(@relabel_hit A x y g E)as H;destruct x as [a|p xs],y as [b|n ys];try discriminate.
 cbn [rename] in H|-*;rewrite match_nodes,H;reflexivity.
Qed.
Lemma hit_of_scan {A:Set}(g:graph S A)w u:scan ps st g w u->
 (match g in graph _ B return graph S B -> Prop with equation x y=>fun rhs=>w=1->encounter ps st x y=Some rhs|_=>fun _=>True end)u.
Proof. intro M;destruct M;cbn;auto;discriminate. Qed.
Lemma unary_stage {A B:Set}(f:A->term T B)(x y:term S A)g:
 stage ps st(equation x y)1 g->stage pt tt(graft i f(equation x y))1(graft i f g).
Proof.
 intros [v [M E]];pose proof(hit_of_scan M eq_refl)as H. exists(graft i f v);split;[apply interact,graft_hit,H|apply same_graph;exact E].

Qed.
Context {Q K V:Type}(data:Q->literal S)(handle:Q->agent_form S)(ret:V->literal S)
(first:K->agent_form S)(second:K->V->agent_form S).
Local Abbreviation original:=(draw data handle ret first second).
Local Abbreviation host:=(draw (fun q=>lit i(data q)) (fun q=>form i(handle q))
 (fun v=>lit i(ret v)) (fun k=>form i(first k)) (fun k v=>form i(second k v))).
Lemma graft_draw {A B:Set}(f:A->term T B)t(o:term S A):
 graft i f(original t o)=host t(sub_term f(rename i o)).
Proof. unfold graft;rewrite drawing,sub_draw;reflexivity. Qed.
Context(run:Q->action Q K V)(join:K->V->V->V).
Hypotheses (enabled:forall q,snd(advance run q)=1)
 (entered:forall (A:Set) q (o:term S A),let '(u,w):=advance run q in stage ps st(original(Job q)o)w(original u o))
 (left_done:forall(A:Set)k v(r o:term S A),encounter ps st(material(ret v))(agent(first k)[r;o])=Some(equation r(agent(second k v)[o])))
 (joined:forall(A:Set)k p v(o:term S A),encounter ps st(material(ret v))(agent(second k p)[o])=Some(original(Returned(join k p v))o)).
Theorem protected_active {A:Set}t d w x(o:term T A):finishes run join t d w x->RadixScatterNextParallel.trail pt tt(host t o)d w(host(Returned x)o).
Proof.
 apply RadixGuarded.traversal.
 - intros B q out;pose proof (@entered unit q (var Datatypes.tt)) as E.
   pose proof(@enabled q)as W;destruct(advance run q)as [u k];cbn [snd] in W;subst k.
   pose proof (@unary_stage unit B (fun _=>out) _ _ _ E)as H.
   change (stage pt tt(graft i(fun _:unit=>out)(original(Job q)(var Datatypes.tt)))1
    (graft i(fun _:unit=>out)(original u(var Datatypes.tt))))in H;now rewrite !graft_draw in H.
 - intros B k v r out;set (from:=fun b:bool=>if b then r else out).
   pose proof (@graft_hit bool B from _ _ _ (@left_done bool k v (var true)(var false)))as E.
   cbn [graft place sub_graph] in E;rewrite !lit_term,!form_term,!sub_agent,sub_material in E;exact E.
 - intros B k p v out;set (from:=fun _:unit=>out).
   pose proof (@graft_hit unit B from _ _ _ (@joined unit k p v (var Datatypes.tt)))as E.
   rewrite graft_draw,lit_term,form_term,sub_agent,sub_material in E;exact E.
Qed.
Theorem installed_active {A:Set}t d w x(o:term T A):finishes run join t d w x->RAMPortTrace.path pt tt(host t o)d w(host(Returned x)o).
Proof. intro H;apply RadixScatterNextParallel.actual,protected_active,H. Qed.
End Open.

Print Assumptions installed_active.
