From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeLoop RadixRAMTreeRuns RadixRAMTreeExecution RadixRAMRequests.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Bank.
Context{U:Set}.
Variables(raw src hd use:term RadixRAMTreeLoop.label U).
Definition more (q o:term RadixRAMTreeLoop.label U):=node(RadixRAMTreeLoop.New(RadixRAMTreeLoop.More true))[q;o].
Definition packet j q:=node(RadixRAMTreeLoop.job(RadixRAMRequests.New(RadixRAMRequests.Job(RadixRAMRequests.tag j))))(map (@RadixRAMTreeLoop.word U)(RadixRAMRequests.fields_of j)++[q]).
Definition start(q:RadixRAMRequests.job(list bool))o:=match q with
 |RadixRAMRequests.sort p=>RadixRAMTreeLoop.sort raw src hd(RadixRAMTreeLoop.word p)(RadixRAMTreeRuns.ret use o)
 |RadixRAMRequests.inline p t=>RadixRAMTreeLoop.resolve raw src hd(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.raw(RadixRAMTreeLoop.word t))(RadixRAMTreeRuns.ret use o)
 |RadixRAMRequests.virtual p a b=>RadixRAMTreeLoop.resolve raw src hd(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.product(RadixRAMTreeLoop.word a)(RadixRAMTreeLoop.word b))(RadixRAMTreeRuns.ret use o)
 |RadixRAMRequests.equal p t=>RadixRAMTreeLoop.act(RadixRAMTreeLoop.send RadixRAMSource.Erased(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word[])(RadixRAMTreeLoop.raw(RadixRAMTreeLoop.word t))raw src hd use o)
 |RadixRAMRequests.paths p q=>RadixRAMTreeLoop.paths raw(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word q)(RadixRAMTreeRuns.pathret src hd use o)
 |RadixRAMRequests.shared _ _ _=>equation(RadixRAMTreeLoop.word[])o end.
Lemma open_ j q o:RadixRAMRequests.tag j<>RadixRAMRequests.JShared->
 RadixBackendWire.path RadixRAMTreeLoop.pos RadixRAMTreeLoop.table(RadixRAMTreeLoop.loop true(packet j q)raw src hd use o)1 1(start j(more q o)).
Proof. destruct j;intro K;try contradiction;apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. Qed.
Lemma close b q o:RadixBackendWire.path RadixRAMTreeLoop.pos RadixRAMTreeLoop.table(RadixRAMTreeLoop.out b raw src hd use(more q o))1 1(RadixRAMTreeLoop.loop b q raw src hd use o).
Proof. destruct b;apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. Qed.
End Bank.
Lemma same_launch {U:Set} raw src hd(u v z o:term RadixRAMTreeLoop.label U)j:
 start(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)(RadixRAMTreeLoop.ordinary u v z)j o=
 RadixRAMTreeExecution.launch raw src hd u v z j o.
Proof. destruct j;reflexivity. Qed.
Print Assumptions open_.
