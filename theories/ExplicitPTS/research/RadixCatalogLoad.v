From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortInjection NetVector.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixLevelDriver.
From PTSrk.ExplicitPTS.research Require RadixGatherDirectory RadixGatherDirectoryBatch RadixGatherDirectoryHost
 RadixGatherDirectoryPorts RadixGatherSeedHost RadixGatherSeedPorts RadixInstalledRank RadixLevelHost
 RadixOpenPorts RadixPorts RadixRankPorts RadixLoadRules RadixDriveRules RadixOccurrenceGroups.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation sym:=RadixLevelHost.symbol.
Local Abbreviation pos:=RadixLevelHost.positive.
Local Abbreviation rules:=RadixLevelHost.table.
Local Abbreviation ld:=RadixLevelHost.Load.
Local Abbreviation dd:=RadixLevelHost.BuildDir.
Local Abbreviation rank:=RadixLevelHost.seed_rank.
Local Abbreviation tree:= (rope RadixGatherDirectory.descriptor).
Record layer:Set:=Layer {h:nat; descriptors:tree}.
Definition batch_of i:=RadixGatherDirectoryBatch.batch(h i)(descriptors i).
Definition valid a f i:=let t:=descriptors i in
 Some t=RadixOccurrenceGroups.pack_rows (h i)(seq_of t) /\ length(seq_of t)<=2^(h i) /\
 length(seq_of t)<=2^f /\ Forall(RadixGatherDirectory.fixed a)(seq_of t).
Definition rounds i a:=let H:=height(descriptors i)in let z:=h i in
 2+(3*H+1+1+(1+z*(6*H+5))+(4*H+z+4*a+7)+2).
Definition work i a:=let K:=leaves(descriptors i)in let z:=h i in
 2+(4*K+1+(1+z*(8*K+3))+(z+4*a+11)*K+2).
Definition sum (cost:layer->nat)(items:list layer):=fold_right (fun i n=>cost i+n) 0 items.
Fixpoint feed {A:Set} a f(items:list layer):term sym A:=match items with
 |[]=>node(ld RadixLoadRules.End)[]
 |i::tl=>node(ld RadixLoadRules.Cell)
   [rename RadixLevelHost.sort(RadixPorts.tree(RadixGatherDirectory.source_graph(descriptors i)));
    RadixInstalledRank.counter rank(h i);RadixGatherDirectoryHost.template a f(h i);feed a f tl]end.
Definition go {A:Set} a f items bs (boot:term sym A):=equation(program a f bs)
 (node(ld RadixLoadRules.Read)[feed a f items;boot]).
Lemma read {A:Set} a f items bs (boot:term sym A):RAMPortTrace.path pos rules(go a f items bs boot)1 1
 (equation(feed a f items)(node(ld RadixLoadRules.Get)[program a f bs;boot])).
Proof. destruct bs;apply RAMPortTrace.one,firing;reflexivity. Qed.
Definition launch {A:Set} v c t(acc o:term sym A):=node(ld RadixLoadRules.Boot)
 [match t with None=>node(rank RadixRankPorts.End)[]|Some u=>RadixGatherSeedHost.obj(RadixGatherSeedPorts.raw u) end;
 RadixGatherSeedHost.obj(RadixGatherSeedPorts.word(repeat false v));RadixInstalledRank.counter rank c;acc;o].
Definition entered {A:Set} a f items bs(boot:term sym A):=
 equation(feed a f items)(node(ld RadixLoadRules.Get)[program a f bs;boot]).
Lemma accept_layer {A:Set} a f i items bs(boot:term sym A):
 RAMPortTrace.path pos rules(entered a f(i::items)bs boot)1 1
 (RadixGatherDirectoryHost.start a f(h i)(descriptors i)(program a f bs)
   (node(ld RadixLoadRules.Read)[feed a f items;boot])).
Proof. apply RAMPortTrace.one,firing;reflexivity. Qed.
Lemma ready {A:Set} a f v c t bs(acc o:term sym A):
 RAMPortTrace.path pos rules(entered a f [] bs (launch v c t acc o))2 2
 (RadixGatherSeedHost.input v c t(loop(program a f bs)acc o)).
Proof. change 2 with(1+1);eapply RAMPortTrace.step;[apply firing;reflexivity|apply RAMPortTrace.one,firing;reflexivity]. Qed.
(** The only rank inputs in this net are the original token words.
    Each level arrives as triples of sites without ranks or home labels. *)
Theorem load {A:Set} a f v c t items:Forall(valid a f)items->
 forall bs(acc o:term sym A),exists d w,RAMPortTrace.path pos rules
 (go a f items bs (launch v c t acc o))d w
 (RadixGatherSeedHost.input v c t(loop(program a f (rev(map batch_of items)++bs))acc o)) /\
 d<=3+sum(fun i=>rounds i a)items /\ w<=3+sum(fun i=>work i a)items.
Proof.
 induction 1 as [|i items [Packed [HC [FC W]]] Rest IH];intros bs acc o.
 - exists (1+2),(1+2);split;[eapply RAMPortTrace.link;[apply read|apply ready]|cbn;auto].
 - set(boot:=launch v c t acc o);set(rest:=node(ld RadixLoadRules.Read)[feed a f items;boot]).
   destruct(@RadixGatherDirectoryHost.instruction A a f(h i)(descriptors i)(program a f bs)rest Packed HC FC W)
     as [_ [r [v0 [Dir [R W0]]]]].
   destruct(IH (batch_of i::bs) acc o)as [e [z [End [E Z]]]].
   exists(1+(1+(r+e))),(1+(1+(v0+z)));split.
   + cbn [map rev];rewrite <-app_assoc;cbn [List.app].
     eapply RAMPortTrace.link;[apply read|]. eapply RAMPortTrace.link;[apply accept_layer|].
     eapply RAMPortTrace.link;[exact Dir|exact End].
   + 
     assert(RR:r+2<=rounds i a)by(unfold rounds;cbn zeta;lia).
     assert(WV:v0+2<=work i a)by(unfold work;cbn zeta;lia).
     change (1+(1+(r+e))<=3+(rounds i a+sum(fun i=>rounds i a)items) /\
       1+(1+(v0+z))<=3+(work i a+sum(fun i=>work i a)items));lia.
Qed.
Print Assumptions load.
