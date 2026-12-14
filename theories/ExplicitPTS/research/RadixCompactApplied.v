From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector ClosedTarget CompactScope RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordRequests.
From PTSrk.ExplicitPTS.research Require RadixCompactListRules RadixCompactListSteps RadixCompactDomainRun RadixCompactDomain RadixPoolPad RadixPoolPadFlow RadixPoolEmit RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixCompactListRules.
Section Host.
Variables (H:Set)(ctrl:R.label->H)(dom:RadixCompactDomain.label->H)(pad:RadixPoolPad.label->H).
Variables (pos:H->bool)(table:H->H->option(graph@{Set Set Set Set} H nat)).
Hypotheses (pc:forall s,pos(ctrl s)=R.pos s)(pd:forall s,pos(dom s)=RadixCompactDomain.pos s)(pp:forall s,pos(pad s)=RadixPoolPad.pos s)
 (rc:forall x y g,R.table x y=Some g->table(ctrl x)(ctrl y)=Some(place ctrl g))
 (rd:forall x y,table(dom x)(dom y)=option_map(place dom)(RadixCompactDomain.table x y))
 (rp:forall x y,table(pad x)(pad y)=option_map(place pad)(RadixPoolPad.table x y)).
Hypotheses (clear:ctrl(R.X R.Drop)=dom(RadixCompactDomain.C RadixCompactDomain.Clear))
 (expand:ctrl(R.X R.Pad)=pad(RadixPoolPad.C RadixPoolPad.Pad))(left:ctrl(R.X R.PadLeft)=pad(RadixPoolPad.C RadixPoolPad.Left))
 (issued:ctrl(R.X R.Issued)=pad(RadixPoolPad.K(RadixPoolEmit.C RadixPoolEmit.Complete)))
 (wordlabel:forall h,dom(RadixCompactDomain.hd h)=pad(RadixPoolPad.wlabel h)).
Definition word {U:Set} w:=rename pad(@RadixPoolPad.word U w).
Definition store {U:Set} t:=rename pad(@RadixPoolPad.store U t).
Lemma word_match {U:Set} w:rename dom(@RadixCompactDomainRun.word U w)=word w.
Proof. induction w as[|a w IH];[change(@node H U(dom(RadixCompactDomain.hd E))[]=@node H U(pad(RadixPoolPad.wlabel E))[]);now rewrite wordlabel|
 change(@node H U(dom(RadixCompactDomain.hd(Digit a)))[rename dom(RadixCompactDomainRun.word w)]=@node H U(pad(RadixPoolPad.wlabel(Digit a)))[word w]);now rewrite wordlabel,IH]. Qed.
Lemma readword {U V:Set} w(f:U->term H V):sub_term f(rename pad(@RadixPoolPad.word U w))=word w.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ pad(fun X=>@RadixPoolPad.word X w));intros;apply RadixPoolPadFlow.raw_word. Qed.
Lemma readstore {U V:Set} t(f:U->term H V):sub_term f(rename pad(@RadixPoolPad.store U t))=store t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ pad(fun X=>@RadixPoolPad.store X t));intros;apply RadixPoolPadFlow.raw_store. Qed.
Lemma release {U:Set} w(a b:term H U):RadixBackendWire.path pos table(equation(word w)(node(ctrl(R.X R.Drop))[a;b]))(1+length w)(1+length w)(equation a b).
Proof. pose proof(@RadixCompactDomainRun.dispose bool w(var true)(var false))as P;set(sub:=fun k:bool=>if k then a else b);
 pose proof(@RadixBackendWire.transferred _ _ _ _ dom sub RadixCompactDomain.pos pos RadixCompactDomain.table table pd rd _ _ _ _ P)as Run;
 unfold graft in Run;cbn [place sub_graph rename sub_term map RadixCompactDomain.c]in Run;rewrite clear,<-word_match;
 assert(E:sub_term sub(rename dom(@RadixCompactDomainRun.word bool w))=rename dom(@RadixCompactDomainRun.word U w))by(apply(@RadixOrdinaryLift.ground _ _ _ _ dom(fun X=>@RadixCompactDomainRun.word X w));intros;apply RadixCompactDomainRun.word_g);
 now rewrite E in Run. Qed.
Section Inputs.
Context {U:Set}.
Variables(raw src heads ord count acc tail outer:term H U).
Definition lift g:=graft ctrl(fun q:term H U=>q)g.
Definition v:=@var R.label(term H U).
Definition start p a b d pool org z:=lift(equation(RadixCompactListSteps.borrowed(v raw)(v src)(v heads)R.Applied(v p)(v a)(v b)(v d))
 (RadixCompactListSteps.classify(v ord)(v count)(v pool)(v org)(v z)(v acc)(v outer)(v tail))).
Definition end_ pool org z acc':=lift(RadixCompactListSteps.run(v raw)(v src)(v heads)(v ord)(v count)(v pool)(v org)(v z)(v outer)(v tail)(v acc')).
Definition cons b i j k:=node(pad(RadixPoolPad.K(RadixPoolEmit.I(RadixPoolEmit.Applied b))))[word i;word j;word k;acc].
Theorem application w lib m rs ids p q r i j code site:
 let k:=S(S(S w))in let f:=S(S k)in let ts:=RadixJointBounds.forest lib in
 scoped_file lib=true->2*RadixArgumentLayout.lib_size lib<=2^k->RadixInternKeys.valid f m rs->
 Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids->
 nth_error(RadixPoolSites.file_at lib 0)i=Some(true,p)->nth_error(RadixPoolSites.file_at lib 0)j=Some(false,q)->In(r,code)(RadixArgumentLayout.records lib 0)->
 p<2^w->q<2^w->r<2^w->length site=w->
 let pool:=store(RadixPoolDirectory.store_for k lib)in let org:=store(RadixPositionTable.origin_db k lib)in let z:=store(RadixPositionTable.position_db f rs ts)in
 exists u n,In(r,u)(RadixJointInput.positions lib) /\let e:=RadixPositionTable.at_pos f rs(AdaptiveMarker.embed(RecordRequests.erase code),u)in
 RadixBackendWire.path pos table(start(word site)(word(digits w p))(word(digits w r))(word(digits w q))pool org z)n n
 (end_ pool org z(cons(RadixPositionTable.closed0 e)(digits f i)(digits f j)(RadixPositionTable.name e))) /\
 (RadixPositionTable.closed0 e=true<->ClosedTarget.closed 0(RecordRequests.erase code)) /\n<=7*w+9*k+23*f+57.
Proof. intros k f ts S Space Good Names Body Dest Arg P Q R0 Site pool org z.
 set(ap:=fun g n h (q:RadixBackendWire.path R.pos R.table g n n h)=>@RadixOrdinaryLift.active _ _ _ _ ctrl(fun q:term H U=>q)R.pos pos R.table table pc rc _ _ _ _ q).
 set(o:=node(ctrl(R.C R.Await))[tail;count;raw;src;heads;ord;outer]).
 destruct(@RadixPoolPadFlow.mixed_width bool w lib m rs ids p q r i j code(var true)(var false)S Space Good Names Body Dest Arg P Q R0)as[u[n[Found[Run[Flag Cost]]]]].
 set(e:=RadixPositionTable.at_pos f rs(AdaptiveMarker.embed(RecordRequests.erase code),u))in *;set(sub:=fun tag:bool=>if tag then acc else o).
 pose proof(@RadixBackendWire.transferred _ _ _ _ pad sub RadixPoolPad.pos pos RadixPoolPad.table table pp rp _ _ _ _ Run)as Fetch.
 unfold graft,RadixPoolPad.start,RadixPoolPadFlow.out in Fetch;cbn[place sub_graph rename sub_term map RadixPoolPad.c RadixPoolPad.k]in Fetch;rewrite !readword,!readstore in Fetch;fold k f ts e pool org z in Fetch.
 set(body:=@word U(digits w p));set(arg:=@word U(digits w r));set(dest:=@word U(digits w q)).
 pose proof(ap _ _ _ (@RadixCompactListSteps.applied (term H U)(v raw)(v src)(v heads)(v ord)(v count)(v pool)(v org)(v z)(v acc)(v outer)(v(word site))(v body)(v arg)(v dest)(v tail)))as Open.
 pose proof(ap _ _ _ (@RadixCompactListSteps.issue (term H U)(v raw)(v src)(v heads)(v ord)(v count)(v pool)(v org)(v z)(v acc)(v outer)(v body)(v arg)(v dest)(v tail)))as Start.
 pose proof(ap _ _ _ (@RadixCompactListSteps.inserted (term H U)(v raw)(v src)(v heads)(v ord)(v count)(v pool)(v org)(v z)(v outer)(v tail)(v(cons(RadixPositionTable.closed0 e)(digits f i)(digits f j)(RadixPositionTable.name e)))))as Done.
 exists u,(1+((1+length site)+(2+(n+1))));split;[exact Found|];cbv zeta;split;[|split;[exact Flag|lia]].
 eapply RadixBackendWire.link;[exact Open|];eapply RadixBackendWire.link;[apply release|];eapply RadixBackendWire.link;[exact Start|];eapply RadixBackendWire.link;[|exact Done].
 unfold ap,lift,graft,RadixCompactListSteps.await in *;cbn[place sub_graph rename sub_term map RadixCompactListRules.c RadixCompactListRules.x v];rewrite expand,left,issued;exact Fetch. Qed.
End Inputs.
End Host.
Print Assumptions application.
