From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector PRAMNames Intervals ClosedTarget RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixAtlasPorts.
From PTSrk.ExplicitPTS.research Require RadixSliceFlow RadixForestCatalog RadixForestRun RadixOperandClasses.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition draw {A:Set}(o:term RadixSliceHost.label A)t:=rename Old(RadixSliceFlow.lift o t).
Definition put {A:Set}(o:term label A)(t:term RadixForestPorts.label unit):=sub_term(fun _:unit=>o)(rename inst t).
Fixpoint local {A:Set}(bs:list bool):term label A:=match bs with []=>node(Old(source End))[]|b::tl=>node(Old(source(Bit b)))[local tl]end.
Fixpoint fieldword {A:Set}(bs:list bool):term label A:=match bs with []=>sort RadixPorts.EndKey[]|b::tl=>sort(RadixPorts.Digit b)[fieldword tl]end.
Definition field {A:Set} f x:term label A:=fieldword(digits f x).
Lemma row_word {A:Set}(o:term RadixSliceHost.label A)bs:draw o(RadixSliceRun.relative bs)=local bs.
Proof. induction bs;[reflexivity|change(node(Old(source(Bit a)))[draw o(RadixSliceRun.relative bs)]=node(Old(source(Bit a)))[local bs]);now rewrite IHbs]. Qed.
Lemma group_word {A:Set}(o:term label A)bs:put o(RadixForestRun.itemword bs)=local bs.
Proof. induction bs;[reflexivity|change(node(Old(source(Bit a)))[put o(RadixForestRun.itemword bs)]=node(Old(source(Bit a)))[local bs]);now rewrite IHbs]. Qed.
Lemma sort_word {A:Set}(o:term label A)bs:put o(rename RadixForestPorts.Bundle(RadixBundleRun.word bs))=fieldword bs.
Proof. induction bs;[reflexivity|change(sort(RadixPorts.Digit a)[put o(rename RadixForestPorts.Bundle(RadixBundleRun.word bs))]=sort(RadixPorts.Digit a)[fieldword bs]);now rewrite IHbs]. Qed.
Definition encode f (z:RadixSliceRun.occurrence):RadixGroupCollect.record:=(fst z,(digits f(fst(snd z)),digits f(snd(snd z)))).
Lemma rows {A:Set}(o:term RadixSliceHost.label A)(s:term label A)f xs:
 draw o(RadixSliceRun.rows f xs)=put s(RadixForestRun.row_wire(map(encode f)xs)).
Proof. induction xs as[|[bs[p e]]xs IH];[reflexivity|];change(node(Old(source Row))[draw o(RadixSliceRun.relative bs);
 node(Old(source Bounds))[draw o(RadixSliceRun.relative(digits f p));draw o(RadixSliceRun.relative(digits f e))];draw o(RadixSliceRun.rows f xs)]=
 node(Old(source Row))[put s(RadixForestRun.itemword bs);node(Old(source Bounds))[put s(RadixForestRun.itemword(digits f p));put s(RadixForestRun.itemword(digits f e))];
 put s(RadixForestRun.row_wire(map(encode f)xs))]);now rewrite !row_word,!group_word,IH. Qed.
Lemma exact_entries f rr t p:map(encode f)(RadixSliceRun.occurrences(RadixSliceForest.owned(RadixClassGroups.name f rr)t p))=RadixForestCatalog.rows f rr t p.
Proof. unfold RadixSliceForest.owned,RadixForestCatalog.rows,RadixForestRun.field_inputs,RadixForestCatalog.names;cbn[RadixSliceRun.occurrences];
 rewrite map_rev,map_map;f_equal;generalize(OccurrenceViews.roots t p)as sites;intro sites;induction sites as[|[x i]ss IH];[reflexivity|cbn[map combine];f_equal;exact IH]. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Definition converted {A:Set} z bs(o:term label A):=equation(if z:bool then c Twins[fieldword bs;fieldword(repeat false(length bs))]else c Single[fieldword bs])o.
Lemma convert {A:Set} bs:forall z(o:term label A),RadixBackendWire.path pos table(equation(local bs)(c(Convert z)[o]))(1+2*length bs)(1+2*length bs)(converted z bs o).
Proof. induction bs as[|b bs IH];intros z o;[destruct z;fire|];
 replace(1+2*length(b::bs))with(1+((1+2*length bs)+1))by(cbn;lia);destruct z;step1;eapply RadixBackendWire.link;[apply IH|fire|apply IH|fire]. Qed.
Definition rawowner f rr(z:tree*nat):=RadixSliceForest.owned(RadixClassGroups.name f rr)(fst z)(snd z).
Lemma forest_entries f rr os:forall p,RadixSliceForest.owned_forest(RadixClassGroups.name f rr)os p=map(rawowner f rr)(RadixCatalog.located p os).
Proof. induction os;intro p;[reflexivity|cbn[RadixSliceForest.owned_forest RadixCatalog.located map];f_equal;apply IHos]. Qed.
Lemma pack {A:Set}(s:term RadixSliceHost.label A)f rr xs:forall (o after:term label A),exists d,RadixBackendWire.path pos table
 (equation(draw s(RadixSliceRun.owners f(map(rawowner f rr)xs)))(c Pack[o]))d d(equation(c Packed[put after(RadixForestCatalog.owners f rr xs)])o) /\ d<=(4*f+6)*length xs+1.
Proof. induction xs as[|[t p]xs IH];intros o after.
 - exists 1;split;[fire|cbn[length];lia].
 - set(e:=p+ClosedTarget.size t);set(row0:=draw s(RadixSliceRun.rows f(RadixSliceRun.occurrences(rawowner f rr(t,p))))).
   set(rest:=draw s(RadixSliceRun.owners f(map(rawowner f rr)xs))).
   set(k1:=c At[local(digits f e);row0;rest;o]);set(k2:=c From[field f p;row0;rest;o]);set(k3:=c Prepend[field f p;field f e;row0;o]).
   pose proof(@convert A(digits f p)false k1)as P;pose proof(@convert A(digits f e)false k2)as E;rewrite digits_length in P,E.
   destruct(IH k3 after)as[d[Run C0]].
   change(draw s(RadixSliceRun.owners f(map(rawowner f rr)((t,p)::xs))))with(node(Old(RadixSliceHost.Rows(RadixSliceRows.C RadixSliceRows.Owners)))
   [draw s(RadixSliceRun.relative(digits f p));draw s(RadixSliceRun.relative(digits f e));row0;rest]);rewrite !row_word.
   eexists;split.
   + step1;eapply RadixBackendWire.link;[exact P|];step1;eapply RadixBackendWire.link;[exact E|];step1;eapply RadixBackendWire.link;[exact Run|].
     unfold k3,row0,rawowner;cbn[fst snd];rewrite(@rows A s after),exact_entries.
     change(put after(RadixForestCatalog.owners f rr((t,p)::xs)))with(fc RadixForestPorts.Owners[
      put after(rename RadixForestPorts.Bundle(RadixBundleRun.word(digits f p)));put after(rename RadixForestPorts.Bundle(RadixBundleRun.word(digits f e)));
      put after(RadixForestRun.row_wire(RadixForestCatalog.rows f rr t p));put after(RadixForestCatalog.owners f rr xs)]);
     rewrite !sort_word;fire.
   + cbn[length];nia. Qed.
Lemma powerword {A:Set}(o:term label A)bs:sub_term(fun _:unit=>o)(rename power(RadixCapacity.word bs))=local bs.
Proof. induction bs;[reflexivity|change(node(Old(source(Bit a)))[sub_term(fun _:unit=>o)(rename power(RadixCapacity.word bs))]=node(Old(source(Bit a)))[local bs]);now rewrite IHbs]. Qed.
Theorem capacity {A:Set} f pin(o:term label A):pin<2^f->RadixCapacity.cap pin<2^f->
 RadixBackendWire.path pos table(equation(local(digits f pin))(pc(RadixCapacity.Scan true)[o]))(1+2*f)(1+2*f)
 (equation(pc(RadixCapacity.Result(RadixCapacity.any(digits f pin))false)[local(digits f pin);local(digits f(RadixCapacity.cap pin))])o).
Proof. intros Pin Limit;pose proof(@RadixCapacity.capacity unit f pin(var tt)Pin Limit)as Run;
 pose proof(@transfer _ unit A power(fun _=>o)RadixCapacity.pos RadixCapacity.table cap_pol cap_hit _ _ _ _ Run)as Go;
 cbn[graft place rename sub_graph sub_term map RadixCapacity.c]in Go;now rewrite !powerword in Go. Qed.
Print Assumptions pack.
