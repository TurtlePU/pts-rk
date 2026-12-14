From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortGraft RAMPortInjection RAMPortExposure.
From PTSrk.ExplicitPTS.research Require Import RadixReplyTraversal RadixOpenPorts.
From PTSrk.ExplicitPTS.research Require RadixScatterNextParallel RadixScatterNextOpen RadixScatterNextAtlasCopy.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module P:=RadixScatterNextParallel. Module C:=RadixScatterNextAtlasCopy.
Definition outlets {S A B:Set}(f:A->term S B)xs:=flat_map(fun x=>root_names(f x))xs.
Lemma sub_root {S A B:Set}(f:A->term S B)t:root_names(sub_term f t)=outlets f(root_names t).
Proof. destruct t;[unfold outlets;cbn [root_names flat_map sub_term];now rewrite app_nil_r|reflexivity]. Qed.
Lemma append_out {S A B:Set}(f:A->term S B)l r:outlets f(l++r)=outlets f l++outlets f r. Proof. apply flat_map_app. Qed.
Lemma un_out {S A B:Set}(f:A->term S B)xs:unbind(outlets(up f)xs)=outlets f(unbind xs).
Proof. induction xs as[|[a|]xs IH];[reflexivity| |].
 - change(unbind(root_names(raise(f a))++outlets(up f)xs)=root_names(f a)++outlets f(unbind xs));rewrite roots_raised,unbind_app,IH;f_equal;destruct(f a);reflexivity.
 - exact IH. Qed.
Lemma roots_sub {S A B:Set}(f:A->term S B)(g:graph S A):root_wires(sub_graph f g)=outlets f(root_wires g).
Proof. revert B f;induction g;intros B f;cbn [root_wires sub_graph];rewrite ?IHg,?IHg1,?IHg2,?sub_root,?append_out,?un_out;reflexivity. Qed.
Lemma none_out {S A B:Set}(f:A->term S B)xs:occurrences(outlets(up f)xs)=occurrences xs.
Proof. induction xs as[|[a|]xs IH];[reflexivity| |].
 - change(occurrences(root_names(raise(f a))++outlets(up f)xs)=occurrences xs);rewrite none_app,roots_raised,none_raised,IH;reflexivity.
 - change(Datatypes.S(occurrences(outlets(up f)xs))=Datatypes.S(occurrences xs));now rewrite IH. Qed.
Lemma exposed_sub {S A B:Set}(g:graph S A)(f:A->term S B):exposed g->exposed(sub_graph f g).
Proof. revert B f;induction g;intros B f H;cbn [sub_graph exposed]in *.
 - exact I.
 - exact I.
 - destruct H as[L R];split;auto.
 - destruct H as[Q N];split;[auto|now rewrite roots_sub,none_out]. Qed.
Definition inert {S A B:Set}(f:A->term S B)x:=exists j,f x=var j.
Lemma inert_up {S A B:Set}(f:A->term S B)xs:Forall(inert f)(unbind xs)->Forall(inert(up f))xs.
Proof. induction xs as[|[a|]xs IH];[constructor| |];cbn [unbind flat_map List.app];intro F;constructor.
 - inversion F as[|? ? [j J] _];subst;exists(Some j);cbn [up];now rewrite J.
 - apply IH;now inversion F.
 - exists None;reflexivity.
 - apply IH,F. Qed.
Lemma scan_sub {S A B:Set}(p:S->bool)(T:S->S->option(graph@{Set Set Set Set} S nat))(g z:graph S A)w(f:A->term S B):
 scan p T g w z->Forall(inert f)(root_wires g)->scan p T(sub_graph f g)w(sub_graph f z).
Proof. intro M;revert B f;induction M;intros B f V;cbn [sub_graph];try constructor.
 - cbn [root_wires]in V;apply Forall_app in V as[L R];destruct x as[a|s xs],y as[b|t ys].
   + inversion L as[|? ? [j J] _];subst;cbn [sub_term];now rewrite J.
   + inversion L as[|? ? [j J] _];subst;cbn [sub_term];now rewrite J.
   + inversion R as[|? ? [j J] _];subst;cbn [sub_term];now rewrite J.
   + rewrite match_nodes,H;reflexivity.
 - destruct x as[a|s xs],y as[b|t ys];try discriminate;rewrite match_nodes,H;reflexivity.
 - apply IHM1;apply Forall_app in V as[F _];exact F.
 - apply IHM2;apply Forall_app in V as[_ F];exact F.
 - apply IHM,inert_up,V. Qed.
Section Install.
Context {S T:Set}(i:S->T)(ps:S->bool)(pt:T->bool)
(st:S->S->option(graph@{Set Set Set Set} S nat))(tt:T->T->option(graph@{Set Set Set Set} T nat)).
Hypotheses (polar:forall s,pt(i s)=ps s)(rules:forall p n,tt(i p)(i n)=option_map(place i)(st p n)).
Theorem install {A B:Set}(f:A->term T B)(g z:graph S A)d w:P.trail ps st g d w z->P.trail pt tt(graft i f g)d w(graft i f z).
Proof. intro Run;induction Run as[g|g h z w d v R Tail IH].
 - apply P.stop.
 - eapply P.step_closed;[|exact IH];destruct R as[u v' E U Roots Scan F].
   eapply P.invisible with(u:=graft i f u)(v:=graft i f v').
   + apply same_graph,E.
   + apply exposed_sub,RAMPortInjection.visible,U.
   + unfold graft;rewrite roots_sub,visible_roots,Roots;reflexivity.
   + apply scan_sub;[apply(available i ps pt st tt polar rules),Scan|rewrite visible_roots,Roots;constructor].
   + apply same_graph,F. Qed.
End Install.
Section Traversal.
Context {Q K V:Type}{S:Set}(p:S->bool)(t:S->S->option(graph@{Set Set Set Set} S nat))(data:Q->literal S)(handle:Q->agent_form S)
(ret:V->literal S)(first:K->agent_form S)(second:K->V->agent_form S)(run:Q->action Q K V)(join:K->V->V->V).
Local Abbreviation graph_of:=(draw data handle ret first second).
Hypotheses (entered:forall (A:Set) q (o:term S A),let '(u,w):=advance run q in stage p t(graph_of(Job q)o)w(graph_of u o))
(left_done:forall(A:Set)k v(r o:term S A),encounter p t(material(ret v))(agent(first k)[r;o])=Some(equation r(agent(second k v)[o])))
(joined:forall(A:Set)k a v(o:term S A),encounter p t(material(ret v))(agent(second k a)[o])=Some(graph_of(Returned(join k a v))o)).
Theorem traversal {A:Set} state d w x(o:term S A):finishes run join state d w x->P.trail p t(graph_of state o)d w(graph_of(Returned x)o).
Proof. induction 1 as[x|v u d w k x B T0 _ IH];[constructor|].
 pose proof(@maximal _ _ _ _ p t data handle ret first second run join entered left_done joined v A o(or_introl B))as M;rewrite T0 in M;destruct M as[g[Scan E]].
 eapply P.step_closed;[eapply P.invisible with(u:=graph_of v o)(v:=g);[apply same|apply RadixReplyTraversal.visible|rewrite interface;destruct v;cbn [busy]in B;try contradiction;reflexivity|exact Scan|exact E]|exact IH]. Qed.
End Traversal.
Section Clone.
Context {T:Set}(i:C.symbol->T)(p:T->bool)(t:T->T->option(graph@{Set Set Set Set} T nat))(pol:forall x,p(i x)=C.positive x)(incl:forall a b g,C.table a b=Some g->t(i a)(i b)=Some(place i g)).
Local Abbreviation data:=(fun q=>lit i(C.target q)).
Local Abbreviation cmd:=(fun q=>form i(C.op q)).
Local Abbreviation ret:=(fun r=>lit i(C.result r)).
Local Abbreviation first:=(fun k=>form i(C.first k)).
Local Abbreviation second:=(fun k r=>form i(C.second k r)).
Theorem duplicate {A:Set} v(o:term T A):exists d,P.trail p t(equation(C.object i v)(node(i(C.Ctl C.Copy))[o]))d(C.fee v)
 (equation(node(i(C.Ctl C.Doubled))[C.object i v;C.object i v])o)/\d<=C.depth v.
Proof. destruct(C.copy_cost v)as[d[Run D]];exists d;split;[|exact D];refine(@traversal _ _ _ _ p t data cmd ret first second C.action_on C.merge _ _ _ A (Job(C.Clone v)) d (C.fee v) v o Run).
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
Print Assumptions install.
Print Assumptions duplicate.
