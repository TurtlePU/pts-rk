From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector RecordCodec PRAMPortData CompactRecords CompactScope RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixPoolWidth.
From PTSrk.ExplicitPTS.research Require RadixOperandForest RadixOperandRaw RadixPoolBank RadixOperandTokenHost RadixOperandTokenFlow RadixArgumentHost RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma relocated p n g:RadixBackendRelocate.table p n=Some g->table(data p)(data n)=Some(place data g).
Proof.
 intro A;assert(I0:RadixOperandInstall.table(RadixOperandInstall.Old p)(RadixOperandInstall.Old n)=Some(place RadixOperandInstall.Old g))by(change(option_map(place RadixOperandInstall.Old)(RadixBackendRelocate.table p n)=Some(place RadixOperandInstall.Old g));now rewrite A).
 assert(Q:RadixOperandTokenHost.Q.table(RadixOperandTokenHost.Q.data p)(RadixOperandTokenHost.Q.data n)=Some(place RadixOperandTokenHost.Q.data g)).
 { unfold RadixOperandTokenHost.Q.data;rewrite RadixOperandTokenHost.Q.embedded_old,I0;cbn [option_map];now rewrite place_twice. }
 pose proof(RadixOperandTokenHost.core_hit _ _ Q)as H0;unfold RadixOperandTokenFlow.data;rewrite place_twice in H0.
 pose proof(RadixArgumentHost.core_hit _ _ H0)as H1;rewrite place_twice in H1.
 pose proof(RadixJointNameHost.input_hit _ _ H1)as H2;rewrite place_twice in H2.
 pose proof(RadixDepthHost.input_hit _ _ H2)as H3;rewrite place_twice in H3.
 pose proof(RadixPositionPorts.front_hit _ _ H3)as H4;rewrite place_twice in H4.
 unfold data,old,RadixPoolHost.fromA,RadixOperandTokenFlow.data;rewrite inherited,RadixPoolHost.front,H4;cbn[option_map];now rewrite !place_twice. Qed.
Lemma lift {X A D:Set}(i:X->label)(f:A->term label D)(a:X->bool)(t:X->X->option(graph@{Set Set Set Set} X nat)):
 (forall s,pos(i s)=a s)->(forall p n g,t p n=Some g->table(i p)(i n)=Some(place i g))->
 forall g u d b,RadixBackendWire.path a t g d b u->RadixBackendWire.path pos table(graft i f g)d b(graft i f u).
Proof. intros Z Rows g u d b Run;induction Run as[g|g mid v n w h Hit Run IH].
 - constructor.
 - eapply RadixBackendWire.step;[|exact IH];destruct Hit;apply RadixBackendWire.firing;eapply RadixScatterNextOpen.graft_hit;eassumption. Qed.
Definition raw mode(t:NetWords.tree):=graft data(fun _:unit=>c RadixOperandWidth.Begin[var tt])(@RadixBackendRelocate.bank unit mode t(var tt)).
Definition reject:=@equation label unit(node e[])(var tt).
Definition pooldata s:=RadixPoolHost.fromA(RadixArgumentHost.Core(RadixOperandTokenFlow.data s)).
Definition marks n:=rename pooldata(@RadixBackendRelocate.marks unit n).
Definition bank t:=rename pooldata(@RadixBackendRelocate.source unit t).
Lemma same_marks {A D:Set}(sub:A->term label D)n:sub_term sub(rename data(@RadixBackendRelocate.marks A n))=rename Old(rename pooldata(@RadixBackendRelocate.marks D n)).
Proof. induction n;[reflexivity|change(node(data(RadixBackendRelocate.New RadixBackendRelocate.Tick))[sub_term sub(rename data(RadixBackendRelocate.marks n))]=
 node(data(RadixBackendRelocate.New RadixBackendRelocate.Tick))[rename Old(rename pooldata(RadixBackendRelocate.marks n))]);now rewrite IHn]. Qed.
Lemma same_bank {A D:Set}(f:A->term label D)t:sub_term f(rename data(@RadixBackendRelocate.source A t))=rename Old(rename pooldata(@RadixBackendRelocate.source D t)).
Proof. unfold RadixBackendRelocate.source;induction t;cbn [PRAMPortData.datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Definition handoff mode w pt n t:=place Old(RadixPoolFlow.source_in w mode pt(marks n)(bank t)(var tt)).
Definition outcome mode w ws t(g:graph label unit):=if RadixBackendScope.accepted mode ws then exists x pt n,
 RadixBackendRelocate.extracted mode(records(map number ws))x n /\ RadixBackendSyntax.represents pt x /\ RadixBackendSyntax.width_ok w pt /\ g=handoff mode(S(S(S w)))pt n t else g=reject.
Theorem raw_width mode w ws t:let q:=length ws in let h:=Nat.log2_up q in q<2^w->Forall(fun x:list bool=>length x=w)ws->
 regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,RadixBackendWire.path pos table(raw mode t)d d g /\outcome mode w ws t g /\d<=667*(q+1)*(w+1)+2*w+4.
Proof. intros q h Q Width Rg E;destruct(@RadixBackendRelocate.connected_relocation_width unit mode w ws t(var tt)Q Width Rg E)as[g[d[Run[Out D]]]];fold q in D.
 pose proof(@lift _ _ _ data(fun _:unit=>c RadixOperandWidth.Begin[var tt])RadixBackendRelocate.pos RadixBackendRelocate.table(fun _=>eq_refl)relocated _ _ _ _ Run)as Parser.
 fold(raw mode t)in Parser;unfold RadixBackendRelocate.width_outcome in Out;unfold outcome;destruct(RadixBackendScope.accepted mode ws)eqn:OK.
 - destruct Out as[x[pt[n[Ex[Rep[Fit ->]]]]]];destruct(@RadixOperandForest.complete _ _ _ Rep)as[a[Pt _]].
   change(RadixBackendWire.path pos table(raw mode t)d d(equation(node(ready mode)[sub_term(fun _:unit=>c RadixOperandWidth.Begin[var tt])(rename data(rename RadixBackendRelocate.Old pt));
   sub_term(fun _:unit=>c RadixOperandWidth.Begin[var tt])(rename data(RadixBackendRelocate.marks n));sub_term(fun _:unit=>c RadixOperandWidth.Begin[var tt])(rename data(RadixBackendRelocate.source t))])(c RadixOperandWidth.Begin[var tt])))in Parser.
   rewrite rename_twice,same_marks,same_bank in Parser.
   assert(Syn:sub_term(fun _:unit=>c RadixOperandWidth.Begin[var tt])(rename(fun x=>data(RadixBackendRelocate.Old x))pt)=rename from_syntax pt)by(rewrite Pt;apply RadixOperandShare.ground).
   rewrite Syn in Parser;change(RadixBackendWire.path pos table(raw mode t)d d(initial mode pt(rename Old(marks n))(rename Old(bank t))(var tt)))in Parser.
   pose proof(@width unit mode pt x w(rename Old(marks n))(rename Old(bank t))(var tt)Rep Fit)as Init.
   assert(End:parsed mode pt(rename Old(marks n))(rename Old(bank t))(var tt)(S(S(S w)))=handoff mode(S(S(S w)))pt n t).
   { unfold handoff,parsed,RadixPoolFlow.source_in,RadixPoolHost.orig,RadixPoolHost.c;cbn[place rename map];unfold field,from_syntax;now rewrite !rename_twice. }
   rewrite End in Init;exists(handoff mode(S(S(S w)))pt n t),(d+(1+(1+((1+2*w)+1))));split;
   [eapply RadixBackendWire.link;[exact Parser|exact Init]|split;[exists x,pt,n;auto|lia]].
 - subst g;exists reject,(d+1);split;[eapply RadixBackendWire.link;[exact Parser|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|split;[reflexivity|lia]]. Qed.
Print Assumptions raw_width.
Definition located w ws t(g:graph label unit):=
 if RadixBackendScope.accepted false ws then exists lib m rs rr ids,
  CompactRecords.parse(records(map number ws))=Some lib /\ scoped_file lib=true /\ (exists pt:term RadixBackendSyntax.label unit,RadixBackendSyntax.represents pt(CompactRecords.library_node lib) /\ RadixBackendSyntax.width_ok w pt) /\
  let k:=S(S(S w)) in let f:=S(S k) in let ts:=RadixJointBounds.forest lib in
  RadixInternKeys.valid f m rs /\ Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
  Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids /\
  g=place Old(RadixPoolBank.output k lib false m rs rr(marks 0)(bank t)(var tt))
 else g=reject.
Lemma finish_charge w q count tokens d v:count<=q->tokens<=3*count+1->
 d<=667*(q+1)*(w+1)+2*w+4->
 v<=8*((w+2)*count)+(47*(S(S(S w)))+w+100)*count+18*(S(S(S w)))+44+
 (45*(S(S(S(S(S w)))))+64+4*(S(S(S w)))+17)*tokens+2*(S(S(S(S(S w)))))+21->
 d+v<=1800*(q+1)*(w+5).
Proof. intros;nia. Qed.
Theorem compact w ws t:let q:=length ws in let h:=Nat.log2_up q in q<2^w->Forall(fun x:list bool=>length x=w)ws->
 regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,RadixBackendWire.path pos table(raw false t)d d g /\located w ws t g /\d<=1800*(q+1)*(w+5).
Proof. intros q h Q Width Rg E;destruct(@raw_width false w ws t Q Width Rg E)as[g[d[First[Out C0]]]].
 unfold outcome in Out;unfold located;destruct(RadixBackendScope.accepted false ws)eqn:OK.
 - destruct Out as[x[pt[n[Ex[Rep[Fit ->]]]]]];destruct Ex as[lib[Parse[-> ->]]].
   assert(Sc:scoped_file lib=true)by(unfold RadixBackendScope.accepted in OK;apply andb_true_iff in OK as[_ OK];
     change(match CompactRecords.parse(records(map number ws))with Some l=>scoped_file l|None=>false end=true)in OK;now rewrite Parse in OK).
   set(k:=S(S(S w)));assert(Len:RadixArgumentLayout.lib_size lib<=q).
   { unfold RadixArgumentLayout.lib_size;rewrite(@RadixOperandRaw.node_count _ _ Parse);apply RadixBackendRelocate.word_bound. }
   assert(Space:2*RadixArgumentLayout.lib_size lib<=2^k)by(unfold k;cbn[Nat.pow];lia).
   destruct(@RadixPoolBank.joint unit k w false pt lib(marks 0)(bank t)(var tt)Rep Fit Sc ltac:(unfold k;lia)ltac:(unfold k;lia)Space)as(m&rs&rr&ids&v&Good&Roots&All&Go&Charge).
   pose proof(@RadixBackendWire.transferred _ _ _ _ Old (@var label unit)RadixPoolHost.pos pos RadixPoolHost.table table (fun _=>eq_refl)inherited _ _ _ _ Go)as Lift.
   unfold graft in Lift;rewrite !graph_id in Lift;exists(place Old(RadixPoolBank.output k lib false m rs rr(marks 0)(bank t)(var tt))),(d+v);split;
   [eapply RadixBackendWire.link;[exact First|exact Lift]|split;[exists lib,m,rs,rr,ids;split;[exact Parse|];split;[exact Sc|];split;[exists pt;auto|auto]|]].
   pose proof(@RadixBackendSyntax.storage_exact unit pt _ Rep w Fit)as Storage;rewrite Storage in Charge;
   eapply finish_charge;[exact Len|apply RadixJointBounds.tokens_length|exact C0|exact Charge].
 - subst g;exists reject,d;split;[exact First|split;[reflexivity|fold q in C0;nia]]. Qed.
Print Assumptions compact.
