From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector PRAMNames Intervals CompactScope CompactRecords RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixJointNameHost.
From PTSrk.ExplicitPTS.research Require RadixJointInput RadixJointBounds RadixSpanBank RadixArgumentFlow RadixArgumentLayout RadixInternBank RadixInternKeys RadixScatterNextOpen RadixOperandClasses.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module F:=RadixArgumentFlow.
Module Q:=RadixJointInput.
Module G:=RadixJointBounds.
Module B:=RadixSpanBank.
Module W:=RadixBackendWire.
Definition field w t:=digits(S(S w))(token_word t).
Definition srcword {A:Set} bs:=rename Input(@F.bytes A bs).
Definition dst {A:Set} bs:=rename Calc(@V.word A bs).
Definition old {A:Set} w ts:=rename Input(@F.words A w ts Q.nil).
Definition target {A:Set} xs:=rename Calc(@V.words A xs).
Definition keep {A:Set} w lib m(h bank o:term J.label A):=c Saved[old w(Q.tokens lib);rename Input(F.directory w(Q.positions lib));
 srcword(digits w(RadixArgumentLayout.lib_size lib));srcword(digits w(RadixArgumentLayout.total(Q.args lib)));rename Input(Q.preserved m h bank o)].
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Lemma translate {A:Set} bs(o:term label A):W.path pos table(equation(srcword bs)(c Translate[o]))(1+2*length bs)(1+2*length bs)
 (equation(c Word[dst bs;srcword bs])o).
Proof. revert o;induction bs as[|a bs IH];intro o;[fire|].
 replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn;lia).
 step1;eapply W.link;[apply IH|fire]. Qed.
Lemma zero {A:Set} bs(o:term label A):W.path pos table(equation(srcword bs)(c Zero[o]))(1+2*length bs)(1+2*length bs)
 (equation(c Pair[srcword bs;dst(repeat false(length bs))])o).
Proof. revert o;induction bs as[|a bs IH];intro o;[fire|].
 replace(1+2*length(a::bs))with(1+((1+2*length bs)+1))by(cbn;lia).
 step1;eapply W.link;[apply IH|fire]. Qed.
Lemma read {A:Set} w ts(o:term label A):let f:=S(S w)in
 W.path pos table(equation(old w ts)(c Read[o]))(1+(2*f+4)*length ts)(1+(2*f+4)*length ts)
 (equation(c Lists[target(map(field w)ts);old w ts])o).
Proof. intro f;revert o;induction ts as[|t ts IH];intro o.
 - rewrite Nat.mul_0_r;fire.
 - replace(1+(2*f+4)*length(t::ts))with(1+((1+2*length(field w t))+(1+((1+(2*f+4)*length ts)+1))))by(unfold field,f;rewrite digits_length;cbn[length];lia).
   step1;eapply W.link;[apply (@translate A (field w t)(c Splice[old w ts;o]))|];step1;
   eapply W.link;[apply(IH(c ConsBack[dst(field w t);srcword(field w t);o]))|fire].
Qed.
Definition entry {A:Set} w ts(o:term label A):=equation(target(map(field w)ts))
 (node(Calc(V.K(V.B.C V.B.Walk)))[dst(digits(S(S w))0);sc V.S.Nil[];vc V.Launch[vc V.Index[o]]]).
Lemma launch {A:Set} w t ts(dir recs args o:term label A):let f:=S(S w) in
 exists d,W.path pos table(equation(old w(t::ts))(node(Input(J.New J.Finish))[dir;recs;args;o]))d d
 (entry w(t::ts)(c Saved[old w(t::ts);dir;recs;args;o])) /\d<=(2*f+4)*length(t::ts)+2*f+5.
Proof. intro f;set(first:=field w t);set(a:=c First[old w ts;dir;recs;args;o]).
 pose proof(@zero A first a)as Z;assert(L:length first=f)by(unfold first,field;apply digits_length).
 rewrite L in Z;replace(repeat false f)with(digits f 0)in Z by (symmetry;apply RadixOperandClasses.zeros).
 eexists;split;[step1;eapply W.link;[exact Z|];step1;eapply W.link;[apply(@read A w(t::ts)(c Start[dst(digits f 0);dir;recs;args;o]))|fire]|lia].
Qed.
Lemma place_front {A:Set} g d v h:W.path J.pos J.table g d v h->W.path pos table(@place _ _ Input A g)d v(place Input h).
Proof. intro Run;assert(G:W.path pos table(graft Input(@var label A)g)d v(graft Input(@var label A)h)).
 { induction Run as[g|g u v n w h Hit Path IH];[constructor|];eapply W.step;[|exact IH];destruct Hit as[x y rhs E];apply W.firing;
   exact(@RadixScatterNextOpen.graft_hit _ _ Input J.pos pos J.table table(fun _=>eq_refl)input_hit A A (@var label A) _ _ _ E). }
 unfold graft in G;now rewrite !RAMPortAlgebra.graph_id in G. Qed.
Lemma word_ground {A D:Set}(f:A->term label D)bs:sub_term f(rename Calc(@V.word A bs))=dst bs.
Proof. induction bs;[reflexivity|change(k(V.P.Bit a)[sub_term f(rename Calc(V.word bs))]=k(V.P.Bit a)[dst bs]);now rewrite IHbs]. Qed.
Lemma words_ground {A D:Set}(f:A->term label D)xs:sub_term f(rename Calc(@V.words A xs))=target xs.
Proof. induction xs;[reflexivity|change(sc V.S.Cons[sub_term f(rename Calc(V.word a));sub_term f(rename Calc(V.words xs))]=sc V.S.Cons[dst a;target xs]);now rewrite word_ground,IHxs]. Qed.
Definition result {A:Set} f ts m rr ids(o:term label A):=graft Calc(fun _:unit=>o)
 (equation(V.c V.Located[B.store m;V.words rr;V.words ids;V.word(digits f 0);
 V.words(map(fun z=>digits f(snd z+ClosedTarget.size(fst z)))(RadixCatalog.located 0 ts));V.ranges(map(B.interval_at f)(B.sites 0 ts))])(var tt)).
Theorem joint {A:Set} w src mode pt lib(h bank o:term J.label A):RadixBackendSyntax.represents pt(CompactRecords.library_node lib)->
 RadixBackendSyntax.width_ok src pt->scoped_file lib=true->src<w->2<=w->2*RadixArgumentLayout.lib_size lib<=2^w->
 let ts:=G.forest lib in let f:=S(S w)in exists m rs rr ids d,
 RadixInternKeys.valid f m rs /\ Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(B.sites 0 ts))ids /\
 (forall i j t p u s a b,nth_error(B.sites 0 ts)i=Some(t,p)->nth_error(B.sites 0 ts)j=Some(u,s)->
 nth_error ids i=Some a->nth_error ids j=Some b->(a=b <-> t=u)) /\
 W.path pos table(place Input(Q.input w mode pt h bank o))d d(result f ts m rr ids(keep w lib mode h bank o)) /\
 d<=5*agents pt+(24*w+src+60)*RadixArgumentLayout.lib_size lib+10*w+29+(36*f+48)*length(Q.tokens lib)+2*f+11.
Proof. intros Rep Width Scoped SW Two Space ts f;destruct(@Q.joint A w src mode pt lib h bank o Rep Width Scoped ltac:(lia) Space)as[d0[Front D0]].
 pose proof(place_front Front)as Read;assert(Txt:RadixInternBank.source ts=Q.tokens lib)by apply G.forest_text.
 assert(Cap:length(RadixInternBank.source ts)<2^f)by(rewrite Txt;apply G.token_space,Space).
 assert(Safe:Forall(fun z=>token_word z<2^f)(RadixInternBank.source ts))by(rewrite Txt;exact(@G.tokens_fit A w src _ lib Rep Width Scoped SW Two)).
 destruct(@B.source unit w ts Cap Safe(var tt))as(m & rs & rr & ids & d1 & Good & Roots & All & Eq & End & C1);fold f in End,C1.
 rewrite Txt in End,C1;set(kont:=keep w lib mode h bank o).
 pose proof(@W.transferred _ _ _ _ Calc(fun _:unit=>kont)V.pos pos V.table table(fun _=>eq_refl)run_table _ _ _ _ End)as Names.
 change(W.path pos table(equation(sub_term(fun _:unit=>kont)(rename Calc(V.words(map(field w)(Q.tokens lib)))))
 (node(Calc(V.K(V.B.C V.B.Walk)))[sub_term(fun _:unit=>kont)(rename Calc(V.word(digits f 0)));sc V.S.Nil[];vc V.Launch[vc V.Index[kont]]]))d1 d1(result f ts m rr ids kont))in Names.
 rewrite words_ground,word_ground in Names.
 destruct(Q.tokens lib)as[|t tl]eqn:Text.
 - exfalso;unfold Q.tokens in Text;apply app_eq_nil in Text as[_ Bad];exact(Q.nonempty lib Bad).
 - destruct(@launch A w t tl (rename Input(F.directory w(Q.positions lib)))(srcword(digits w(RadixArgumentLayout.lib_size lib)))
     (srcword(digits w(RadixArgumentLayout.total(Q.args lib))))(rename Input(Q.preserved mode h bank o)))as[d2[Go D2]].
   exists m,rs,rr,ids,(d0+(d2+d1));split;[exact Good|];split;[exact Roots|];split;[exact All|];split;[exact Eq|];split.
   + eapply W.link;[exact Read|];eapply W.link;[exact Go|];unfold kont,keep in Names|-*;rewrite Text in Names|-*;exact Names.
   + unfold f in *;nia.
Qed.
Print Assumptions joint.
