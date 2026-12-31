From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMNames Intervals CompactScope CompactRecords RecordCodec RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixSerialCatalogPorts.
From PTSrk.ExplicitPTS.research Require RadixAtlasFlow RadixPoolSerial RadixPoolRaw RadixPoolBank RadixOperandForest RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition raw x:=Front(RadixPoolSerial.Core x).
Definition pool x:=raw(RadixPoolWidth.Old x).
Definition sub(x:term RadixPoolHost.label unit):term label unit:=rename pool x.
Lemma rawhit c p n g:RadixPoolWidth.table p n=Some g->table c(raw p)(raw n)=Some(place raw g).
Proof. intro E;assert(P:RadixPoolSerial.rules c(RadixPoolSerial.Core p)(RadixPoolSerial.Core n)=Some(place RadixPoolSerial.Core g))by(cbn[RadixPoolSerial.rules];now rewrite E).
 pose proof(fronthit c _ _ P)as H;now rewrite place_twice in H. Qed.
Lemma lift_raw c g d v h:RadixBackendWire.path RadixPoolWidth.pos RadixPoolWidth.table g d v h->
 RadixBackendWire.path pos(table c)(@place _ _ raw unit g)d v(place raw h).
Proof. intro P;assert(H:RadixBackendWire.path pos(table c)(graft raw(@var label unit)g)d v(graft raw(@var label unit)h)).
 { induction P;[constructor|];eapply RadixBackendWire.step;[|exact IHP];destruct H;apply RadixBackendWire.firing;
 exact(@RadixScatterNextOpen.graft_hit _ _ raw RadixPoolWidth.pos pos RadixPoolWidth.table(table c)(fun _=>eq_refl)(@rawhit c) unit unit (@var label unit) _ _ _ H). }
 unfold graft in H;now rewrite !graph_id in H. Qed.
Definition input t:=place raw(RadixPoolRaw.raw false t).
Definition reject:=place raw RadixPoolRaw.reject.
Definition output w lib m rs rr t:=let u:=term RadixPoolHost.label unit in
 graft inst sub(@RadixAtlasFlow.output u w lib false m rs rr(var(RadixPoolRaw.marks 0))(var(RadixPoolRaw.bank t))(var(RadixPoolFlow.saved w lib(var tt)))).
Lemma measured w q a s toks d v:
 a<=q->s+1<=toks->toks<=3*a+1->d<=1800*(q+1)*(w+5)->
 let k:=S(S(S w))in let f:=S(S k)in
 v<=(7*f+15)*toks+(65*f+146)*s+2*k+8*f+28->
 d+v<=2800*(q+1)*(w+5).
Proof. intros A B C D k f P;unfold f,k in P;nia. Qed.
Lemma cap_prefix lib:RadixCatalog.operands_size(RadixOperands.file_operands lib)+1<=length(RadixJointInput.tokens lib).
Proof. unfold RadixJointInput.tokens,RadixJointInput.operands,RadixCatalog.catalog_text;
 rewrite !length_app,RadixCatalog.flat_prefix_length;cbn[AdaptiveMarker.marker prefix length];lia. Qed.
Definition result w ws t(g:graph label unit):=
 if RadixBackendScope.accepted false ws then exists lib m rs rr ids,
  CompactRecords.parse(records(map number ws))=Some lib /\scoped_file lib=true /\
  let k:=S(S(S w))in let f:=S(S k)in let ts:=RadixJointBounds.forest lib in
  RadixInternKeys.valid f m rs /\Forall2(RadixInternKeys.has rs)(map(RadixInternKeys.encode f)ts)rr /\
  Forall2(RadixInternKeys.has rs)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids /\g=output k lib m rs rr t
 else g=reject.
Theorem compact c w ws t:let q:=length ws in let h:=Nat.log2_up q in q<2^w->Forall(fun x:list bool=>length x=w)ws->
 regular h t->words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,RadixBackendWire.path pos(table c)(input t)d d g /\result w ws t g /\d<=2800*(q+1)*(w+5).
Proof. intros q h Q Width Rg E;destruct(@RadixPoolRaw.compact w ws t Q Width Rg E)as[g[d[P[Out C0]]]];fold q in C0;
 pose proof(lift_raw c P)as Run;unfold result,RadixPoolRaw.located in *;destruct(RadixBackendScope.accepted false ws)eqn:OK.
 - destruct Out as[lib[m[rs[rr[ids[Parse[Sc[[pt[Rep Fit]][Good[Roots[Names ->]]]]]]]]]]].
   destruct(@RadixOperandForest.complete _ _ _ Rep)as[x[-> Eq]];set(u:=(term RadixPoolHost.label unit:Set)).
   assert(RepX:RadixBackendSyntax.represents(@RadixOperandForest.drawing u x)(CompactRecords.library_node lib))by(rewrite Eq;apply RadixOperandForest.layout).
   pose proof(@RadixArgumentFlow.var_width unit u w x Fit)as WidthX;set(k:=S(S(S w))).
   assert(Len:RadixArgumentLayout.lib_size lib<=q)by(unfold RadixArgumentLayout.lib_size;rewrite(@RadixOperandRaw.node_count _ _ Parse);apply RadixBackendRelocate.word_bound).
   assert(Space:2*RadixArgumentLayout.lib_size lib<=2^k)by(unfold k;cbn[Nat.pow];lia).
   destruct(@RadixAtlasFlow.positions u k w false(@RadixOperandForest.drawing u x)lib m rs rr ids
    (var(RadixPoolRaw.marks 0))(var(RadixPoolRaw.bank t))(var(RadixPoolFlow.saved k lib(var tt)))RepX WidthX Sc ltac:(unfold k;lia)ltac:(unfold k;lia)Space Good Names)as[v[Go C1]].
   pose proof(@backend u unit c sub _ _ _ _ Go)as Follow.
   assert(Socket:place raw(place RadixPoolWidth.Old(RadixPoolBank.output k lib false m rs rr(RadixPoolRaw.marks 0)(RadixPoolRaw.bank t)(var tt)))=
   graft inst sub(place RadixAtlasPorts.Old(place RadixSliceHost.Old(RadixPositionFlow.output k lib false m rs rr
   (var(RadixPoolRaw.marks 0))(var(RadixPoolRaw.bank t))(var(RadixPoolFlow.saved k lib(var tt))))))).
   { unfold RadixPoolBank.output,graft;rewrite !plugging,!place_twice;apply graph_ext;intro j;rewrite rename_twice;reflexivity. }
   fold k in Run;rewrite Socket in Run;exists(output k lib m rs rr t),(d+v);split;[eapply RadixBackendWire.link;[exact Run|exact Follow]|split].
   + exists lib,m,rs,rr,ids;repeat first[assumption|split];reflexivity.
   + eapply measured;[exact Len|apply cap_prefix|apply RadixJointBounds.tokens_length|exact C0|exact C1].
 - subst g;exists reject,d;split;[exact Run|split;[reflexivity|nia]]. Qed.
Print Assumptions compact.
