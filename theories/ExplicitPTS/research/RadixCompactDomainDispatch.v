From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector ClosedTarget CompactRecords RAMDeclarations RAMPlacement RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordRequests.
From PTSrk.ExplicitPTS.research Require RadixCompactListRules RadixCompactListSteps RadixCompactDomainRun RadixCompactDomain RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module R:=RadixCompactListRules.
Section Host.
Variables (H:Set)(ctrl:R.label->H)(dom:RadixCompactDomain.label->H)(pos:H->bool)(table:H->H->option(graph@{Set Set Set Set} H nat)).
Hypotheses (pc:forall s,pos(ctrl s)=R.pos s)(pd:forall s,pos(dom s)=RadixCompactDomain.pos s)
 (rc:forall x y g,R.table x y=Some g->table(ctrl x)(ctrl y)=Some(place ctrl g))
 (rd:forall x y,table(dom x)(dom y)=option_map(place dom)(RadixCompactDomain.table x y))
 (clear:ctrl(R.X R.Drop)=dom(RadixCompactDomain.C RadixCompactDomain.Clear))
 (calc:ctrl(R.X R.DeclCalc)=dom(RadixCompactDomain.K(RadixRAMStatements.alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus true Eq))))
 (select:ctrl(R.X R.DeclSelect)=dom(RadixCompactDomain.K(RadixRAMStatements.New RadixRAMStatements.Select)))
 (take:ctrl(R.X R.DomainTake)=dom(RadixCompactDomain.C RadixCompactDomain.Take))
 (yes:ctrl(R.X R.DomainPresent)=dom(RadixCompactDomain.C RadixCompactDomain.Valid))
 (no:ctrl(R.X R.DomainAbsent)=dom(RadixCompactDomain.C RadixCompactDomain.Invalid)).
Definition word {U:Set} w:=rename dom(@RadixCompactDomainRun.word U w).
Definition store {U:Set} t:=rename dom(@RadixCompactDomainRun.store U t).
Lemma word_g {U V:Set} w(f:U->term H V):sub_term f(rename dom(@RadixCompactDomainRun.word U w))=word w.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ dom(fun X=>@RadixCompactDomainRun.word X w));intros;apply RadixCompactDomainRun.word_g. Qed.
Lemma store_g {U V:Set} t(f:U->term H V):sub_term f(rename dom(@RadixCompactDomainRun.store U t))=store t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ dom(fun X=>@RadixCompactDomainRun.store X t));intros;apply RadixCompactDomainRun.store_g. Qed.
Section Inputs.
Context {U:Set}.
Variables(src hd ord pool org slot acc tail outer:term H U).
Definition lift g:=graft ctrl(fun q:term H U=>q)g.
Definition v:=@var R.label(term H U).
Definition frame a:=node(ctrl(R.C R.Shared))[a;tail;src;hd;ord;pool;org;slot;acc;outer].
Definition run t n site id arg:=lift(RadixCompactListSteps.run(v(store t))(v src)(v hd)(v ord)(v(word n))(v pool)(v org)(v slot)(v outer)(R.x R.SharedJob[v(word site);v(word id);v arg;v tail])(v acc)).
Definition answer opt t n arg:=match opt with None=>equation(node(ctrl(R.X R.DomainAbsent))[store t;word n])(frame arg)
 |Some p=>equation(node(ctrl(R.X R.DomainPresent))[store t;word n;word p])(frame arg)end.
Theorem inspect w rs t n site id arg ty:let xs:=map RadixBackendIndexed.decoded rs in let q:=statement_address xs 0(number n)(number id)in
 RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length n=w->length id=w->length rs<2^w->number id<number n->placed xs q(raw_node ty)->
 exists d,RadixBackendWire.path pos table(run t n site id arg)d d(answer(RadixCompactDomainRun.domain w q ty)t n arg)/\d<=40*w+65+length site.
Proof. intros xs q M Wide Nc Id Size Valid Pl;set(o:=frame arg).
 destruct(@RadixCompactDomainRun.declared unit w rs t n id ty(var tt)M Wide Nc Id Size Valid Pl)as[d[Read Cost]].
 pose proof(@RadixBackendWire.transferred _ _ _ _ dom(fun _:unit=>o)RadixCompactDomain.pos pos RadixCompactDomain.table table pd rd _ _ _ _ Read)as Get.
 fold xs q in Get;unfold graft,RadixCompactDomain.select in Get;cbn [place sub_graph rename sub_term map RadixCompactDomain.c]in Get;rewrite !word_g,!store_g in Get.
 set(nxt:=node(ctrl(R.X R.DeclCalc))[word id;node(ctrl(R.X R.DeclSelect))[store t;node(ctrl(R.X R.DomainTake))[frame arg]]]).
 set(free:=fun i:bool=>if i then word n else nxt).
 pose proof(@RadixBackendWire.transferred _ _ _ _ dom free RadixCompactDomain.pos pos RadixCompactDomain.table table pd rd _ _ _ _ (@RadixCompactDomainRun.dispose bool site(var true)(var false)))as Drop;
 unfold graft in Drop;cbn [place sub_graph rename sub_term map RadixCompactDomain.c]in Drop;rewrite word_g in Drop.
 pose proof(@RadixOrdinaryLift.active _ _ _ _ ctrl(fun q:term H U=>q)R.pos pos R.table table pc rc _ _ _ _
 (@RadixCompactListSteps.remote_start(term H U)(v(store t))(v src)(v hd)(v ord)(v(word n))(v pool)(v org)(v slot)(v acc)(v outer)(v(word site))(v(word id))(v arg)(v tail)))as Open.
 exists(1+((1+length site)+d));split;[|lia];eapply RadixBackendWire.link;[exact Open|].
 unfold RadixCompactListSteps.choose,RadixCompactListSteps.shared,R.x,R.c,graft;cbn[place sub_graph rename sub_term map v];rewrite clear;eapply RadixBackendWire.link;[exact Drop|].
 unfold free,nxt;rewrite calc,select,take;destruct(RadixCompactDomainRun.domain w q ty)as[k|]eqn:How;
 cbn [RadixCompactDomainRun.answer RadixCompactDomain.c graft place sub_graph rename sub_term map]in Get;
 rewrite ?word_g,?store_g in Get;cbn[answer];rewrite ?yes,?no;exact Get. Qed.
End Inputs.
End Host.
Print Assumptions inspect.
