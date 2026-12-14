From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector PRAMNames Intervals CompactScope CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixDepthHost.
From PTSrk.ExplicitPTS.research Require RadixDepthForest RadixJointNames RadixJointBounds RadixJointInput RadixArgumentFlow RadixArgumentLayout RadixInternBank RadixSpanBank RadixInternKeys.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module F:=RadixDepthForest. Module N:=RadixJointNames. Module G:=RadixJointBounds. Module Q:=RadixJointInput. Module L:=RadixArgumentLayout.
Definition di {A:Set} s(xs:list(term label A)):=node(installed(P.C s))xs.
Definition old {A:Set} w ts:term label A:=rename Base(N.old w ts).
Definition bs {A:Set} xs:term label A:=rename installed(P.flags xs).
Lemma word {A B:Set}(f:A->term label B)xs:sub_term f(rename installed(@P.word A xs))=rename Base(N.srcword xs).
Proof. induction xs;[reflexivity|change(node(Base(J.src(I.Bit a)))[sub_term f(rename installed(P.word xs))]=node(Base(J.src(I.Bit a)))[rename Base(N.srcword xs)]);now rewrite IHxs]. Qed.
Lemma words {A B:Set}(f:A->term label B)w ts:sub_term f(rename installed(@P.words A(F.encoded_list w ts)))=old w ts.
Proof. induction ts;[reflexivity|change(di P.Cons[sub_term f(rename installed(P.word(F.encoded w a)));sub_term f(rename installed(P.words(F.encoded_list w ts)))]=di P.Cons[rename Base(N.srcword(F.encoded w a));old w ts]);now rewrite word,IHts]. Qed.
Lemma flag_bits {A B:Set}(f:A->term label B)xs:sub_term f(rename installed(@P.flags A xs))=bs xs.
Proof. induction xs;[reflexivity|change(di(P.Flag a)[sub_term f(rename installed(P.flags xs))]=di(P.Flag a)[bs xs]);now rewrite IHxs]. Qed.
Definition carrying {A:Set}(m rr ids zero ends spans dir n k park:term label A):=node Hold[m;rr;ids;zero;ends;spans;dir;n;k;park].
Definition old_result {A:Set} w ts(m rr ids zero ends spans dir n k park:term label A):=
 equation(node(Base(J.Calc(V.C V.Located)))[m;rr;ids;zero;ends;spans])(node(Base(J.C J.Saved))[old w(F.text ts);dir;n;k;park]).
Definition completed {A:Set} w ts(m rr ids zero ends spans dir n k park:term label A):=
 equation(di P.Done[old w(F.text ts);bs(F.bank ts)])(carrying m rr ids zero ends spans dir n k park).
Theorem scan {A:Set} w ts:2<=w->Forall(fun z=>token_word z<2^(S(S w)))(F.text ts)->forall(m rr ids zero ends spans dir n k park:term label A),
 exists d,W.path pos table(old_result w ts m rr ids zero ends spans dir n k park)d d(completed w ts m rr ids zero ends spans dir n k park) /\d<=(4*w+17)*length(F.text ts)+4.
Proof. intros Wide Fits m rr ids zero ends spans dir n k park;set(o:=carrying m rr ids zero ends spans dir n k park).
 destruct(@F.source unit w ts Wide Fits(var tt))as[d[T Cost]].
 pose proof(@transfer _ _ _ installed(fun _:unit=>o)P.pos P.table polarity read_hit _ _ _ _ T)as Path.
 change(W.path pos table(equation(sub_term(fun _:unit=>o)(rename installed(P.words(F.encoded_list w(F.text ts)))))(di P.Reverse[di P.Nil[];o]))d d
 (equation(di P.Done[sub_term(fun _:unit=>o)(rename installed(P.words(F.encoded_list w(F.text ts))));sub_term(fun _:unit=>o)(rename installed(P.flags(F.bank ts)))])o))in Path;
 rewrite !words,flag_bits in Path;exists(1+d);split;[eapply W.step with(v:=1);[apply W.firing;reflexivity|exact Path]|lia].
Qed.
Definition transport {A:Set} (o:term J.label A)(t:term V.label unit):term label A:=rename Base(sub_term(fun _:unit=>o)(rename J.Calc t)).
Definition fields {A:Set} w lib mode(h bank o:term RadixArgumentHost.label A):=N.keep w lib mode h bank o.
Definition output {A:Set} w lib mode trie rr ids(h bank o:term RadixArgumentHost.label A):=
 let f:=S(S w)in let ts:=G.forest lib in let lift:=transport(fields w lib mode h bank o)in
 completed w ts(lift(RadixSpanBank.store trie))(lift(V.words rr))(lift(V.words ids))(lift(V.word(digits f 0)))
  (lift(V.words(map(fun z=>digits f(snd z+ClosedTarget.size(fst z)))(RadixCatalog.located 0 ts))))
  (lift(V.ranges(map(RadixSpanBank.interval_at f)(RadixSpanBank.sites 0 ts))))
  (rename Base(rename J.Input(RadixArgumentFlow.directory w(Q.positions lib))))
  (rename Base(N.srcword(digits w(L.lib_size lib))))(rename Base(N.srcword(digits w(L.total(Q.args lib)))))
  (rename Base(rename J.Input(Q.preserved mode h bank o))).
Theorem joint {A:Set} w src mode pt lib(h bank o:term RadixArgumentHost.label A):RadixBackendSyntax.represents pt(CompactRecords.library_node lib)->
 RadixBackendSyntax.width_ok src pt->scoped_file lib=true->src<w->2<=w->2*L.lib_size lib<=2^w->
 let ts:=G.forest lib in let f:=S(S w)in exists m rs rr ids d,
 RadixInternKeys.valid f m rs /\ Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids /\
 (forall i j t p u s a b,nth_error(RadixSpanBank.sites 0 ts)i=Some(t,p)->nth_error(RadixSpanBank.sites 0 ts)j=Some(u,s)->
 nth_error ids i=Some a->nth_error ids j=Some b->(a=b <-> t=u)) /\
 W.path pos table(place Base(place J.Input(Q.input w mode pt h bank o)))d d(output w lib mode m rr ids h bank o) /\
 d<=5*agents pt+(24*w+src+60)*L.lib_size lib+10*w+29+(36*f+48+4*w+17)*length(Q.tokens lib)+2*f+15.
Proof. intros Rep Width Scoped SW Two Space ts f;destruct(@N.joint A w src mode pt lib h bank o Rep Width Scoped SW Two Space)as(m&rs&rr&ids&d&Valid&Roots&All&Exact&Run&C).
 pose proof(@transfer _ _ _ Base(@var label A)J.pos J.table(fun _=>eq_refl)input_hit _ _ _ _ Run)as First;unfold graft in First;rewrite !graph_id in First.
 assert(Text:F.text ts=Q.tokens lib)by apply G.forest_text;assert(Safe:Forall(fun z=>token_word z<2^f)(F.text ts))by(rewrite Text;exact(@G.tokens_fit A w src _ lib Rep Width Scoped SW Two)).
 unfold N.result,N.keep in First;cbn [graft place sub_graph rename map sub_term V.c J.c]in First.
 exists m,rs,rr,ids;unfold output;fold ts f;cbn zeta;match goal with |-context[completed _ _ ?a ?b ?c ?e ?g ?i ?j ?k ?l ?q]=>
 destruct(@scan A w ts Two Safe a b c e g i j k l q)as[x[Next D0]]end.
 exists(d+x);split;[exact Valid|];split;[exact Roots|];split;[exact All|];split;[exact Exact|];split.
 - eapply W.link;[exact First|];unfold old_result,old in Next;rewrite Text in Next at 1;exact Next.
 - rewrite Text in D0;fold f in C;nia.
Qed.
Print Assumptions joint.
