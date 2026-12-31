From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk.ExplicitPTS Require Import NetWords NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixCompactHostWords RadixCompactAccum RadixRAMCompactMeasured RadixCompactListRules RadixCompactSockets.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Notation H:=RadixCompactHost.label. Local Notation stage:=RadixCompactHost.stage. Local Notation word:=RadixCompactHostWords.word. Local Notation store:=RadixCompactHostWords.store.
Definition req x:=RadixCompactHost.tree(RadixRAMTreeLoop.job x).
Lemma same_word {A U:Set}(wire:A->term H U)b:sub_term wire(rename req(@RadixRAMRequests.word A b))=word b.
Proof. pose proof(RadixCompactHostWords.wired_word wire b)as E;unfold RadixRAMTreeLoop.word,RadixRAMDispatch.word,RadixRAMRankAnswer.word in E;now rewrite !rename_twice in E. Qed.
Lemma same_store {A U:Set}(wire:A->term H U)t:sub_term wire(rename req(@RadixRAMRequests.store A t))=store t.
Proof. pose proof(RadixCompactHostWords.wired_store wire t)as E;unfold RadixRAMTreeLoop.store,RadixRAMDispatch.store,RadixRAMRankAnswer.store in E;now rewrite !rename_twice in E. Qed.
Lemma same_queue {A U:Set}(wire:A->term H U)js:sub_term wire(rename req(RadixRAMRequests.queue js(node(RadixRAMRequests.New RadixRAMRequests.Nil)[])))=RadixCompactAccum.queue stage word js.
Proof. induction js as[|j js IH];[reflexivity|destruct j;cbn [RadixRAMRequests.queue RadixRAMRequests.tag RadixRAMRequests.fields_of RadixCompactAccum.queue RadixCompactAccum.item map List.app rename sub_term];rewrite !same_word,IH;reflexivity]. Qed.
Definition nil_ {U:Set}:term H U:=node(RadixCompactHost.row RadixPoolEmit.Nil)[].
Definition socket {U:Set} ord pool org slot bank(o:term H U):=node(RadixCompactHost.ctl RadixCompactListRules.Enter)[ord;pool;org;slot;nil_;bank;o].
Lemma opened {U:Set} raw jobs c src env h hd a ord pool org slot bank(o:term H U):let enter:=socket ord pool org slot bank o in
 graft req(fun _:unit=>enter)(RadixRAMCompactRequests.assets raw jobs c src env h hd a(var tt))=
 RadixCompactAccum.enter stage word(store raw)(store src)(store hd)ord(word c)pool org slot bank(store env)(word h)(sub_term(fun _:unit=>enter)(rename req(RadixRAMRequestFlow.mark 0)))(word a)jobs nil_ o.
Proof. intro enter;unfold RadixCompactAccum.enter,RadixRAMCompactRequests.assets,RadixRAMRequestFlow.output,RadixRAMRequestFlow.assets,graft;cbn[place rename sub_graph sub_term map];rewrite !same_store,!same_word,same_queue;reflexivity. Qed.
Print Assumptions opened.
