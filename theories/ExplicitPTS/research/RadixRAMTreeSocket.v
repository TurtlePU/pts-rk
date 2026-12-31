From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetWords NetBits PRAMPortData RAMPortGraph PRAMPortSignature RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeLoop RadixRAMTreeRuns RadixRAMTreeReclaim RadixRAMTreeReady RadixRAMTreeEntry RadixRAMTreeBridge RadixRAMTreeHost RadixRAMTreeIngress RadixRAMTreeActions RadixOrdinaryLift RadixPositiveSpace RadixRAMRequestFlow.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition lp s:=RadixRAMTreeHost.queue(RadixRAMTreeReclaim.lift s).
Definition close {U:Set}(o:term RadixRAMTreeHost.label U):=node(RadixRAMTreeHost.queue RadixRAMTreeReclaim.Close)[o].
Lemma twice {A B C I J K:Set}(i:A->B)(j:B->C)(f:I->term B J)(g:J->term C K)(x:graph A I):graft j g(graft i f x)=graft(fun z=>j(i z))(fun u=>sub_term g(rename j(f u)))x.
Proof. unfold graft;now rewrite plugging,graph_comp,place_twice. Qed.
Lemma loop_hit c p n z:RadixRAMTreeLoop.table p n=Some z->RadixRAMTreeHost.table c(lp p)(lp n)=Some(place lp z).
Proof. intro Rule;pose proof(@RadixRAMTreeReclaim.base_rules p n)as A;rewrite Rule in A;pose proof(@RadixRAMTreeHost.queue_hit c _ _ _ A)as B;now rewrite place_twice in B. Qed.
Lemma loop_pos p:RadixRAMTreeHost.pos(lp p)=RadixRAMTreeLoop.pos p. Proof. unfold lp;rewrite RadixRAMTreeHost.queue_pol;reflexivity. Qed.
Lemma loop_store {A U:Set} (f:A->term RadixRAMTreeHost.label U)t:sub_term f(rename lp(@RadixRAMTreeLoop.store A t))=RadixRAMTreeIngress.heap t.
Proof. unfold RadixRAMTreeIngress.heap,RadixRAMTreeReclaim.store;rewrite rename_twice;apply(@RadixOrdinaryLift.ground RadixRAMTreeLoop.label RadixRAMTreeHost.label A U lp(fun X=>@RadixRAMTreeLoop.store X t)f);intros;rewrite RadixRAMTreeRuns.loop_store at 1;unfold RadixRAMTreeRuns.mem;apply RadixRAMTreeRuns.trie_store. Qed.
Lemma loop_word {A U:Set} (f:A->term RadixRAMTreeHost.label U)k:sub_term f(rename lp(@RadixRAMTreeLoop.word A k))=rename RadixRAMTreeHost.queue(@RadixRAMTreeReclaim.bits U k).
Proof. unfold RadixRAMTreeReclaim.bits;rewrite rename_twice;apply(@RadixOrdinaryLift.ground RadixRAMTreeLoop.label RadixRAMTreeHost.label A U lp(fun X=>@RadixRAMTreeLoop.word X k)f);intros;rewrite <-RadixRAMTreeRuns.tw at 1;apply RadixRAMTreeRuns.trie_word. Qed.
Lemma queue_store {A U:Set} (f:A->term RadixRAMTreeHost.label U)t:sub_term f(rename RadixRAMTreeHost.queue(@RadixRAMTreeReclaim.store A t))=RadixRAMTreeIngress.heap t.
Proof. unfold RadixRAMTreeReclaim.store;rewrite rename_twice;apply loop_store. Qed.
Lemma queue_word {A U:Set}(f:A->term RadixRAMTreeHost.label U)k:sub_term f(rename RadixRAMTreeHost.queue(@RadixRAMTreeReclaim.bits A k))=rename RadixRAMTreeHost.queue(@RadixRAMTreeReclaim.bits U k).
Proof. unfold RadixRAMTreeReclaim.bits at 1;rewrite rename_twice;apply loop_word. Qed.
Lemma physical {A U:Set}(f:A->term RadixRAMTreeHost.label U)t:sub_term f(rename RadixRAMTreeHost.queue(@RadixRAMTreeEntry.bits A t))=rename RadixRAMTreeHost.queue(@RadixRAMTreeEntry.bits U t).
Proof. unfold RadixRAMTreeEntry.bits;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Definition mapped {A:Set}t syn origins slots(o:term RadixRAMTreeHost.label A):=graft lp(fun _:unit=>close o)(@RadixRAMTreeReady.mapped unit t(RadixRAMTreeLoop.ordinary(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store origins)(RadixRAMTreeLoop.store slots))(var tt)).
Lemma starts {U:Set}t sy orig slots(o:term RadixRAMTreeHost.label U):mapped t sy orig slots o=RadixRAMTreeBridge.run RadixRAMTreeHost.gate(rename RadixRAMTreeHost.queue(@RadixRAMTreeEntry.bits U t))(RadixRAMTreeIngress.heap sy)(RadixRAMTreeIngress.heap orig)(RadixRAMTreeIngress.heap slots)o.
Proof. unfold mapped,RadixRAMTreeReady.mapped;rewrite twice. pose proof(f_equal(graft RadixRAMTreeHost.queue(fun _:unit=>o))(@RadixRAMTreeEntry.activate unit true t(RadixRAMTreeEntry.sink(RadixRAMTreeReclaim.store sy)(RadixRAMTreeReclaim.store orig)(RadixRAMTreeReclaim.store slots)(var tt))))as P;rewrite twice in P.
 assert(B:graft RadixRAMTreeHost.queue(fun _:unit=>o)(RadixRAMTreeEntry.circuit true(@RadixRAMTreeEntry.bits unit t)(RadixRAMTreeEntry.sink(RadixRAMTreeReclaim.store sy)(RadixRAMTreeReclaim.store orig)(RadixRAMTreeReclaim.store slots)(var tt)))=RadixRAMTreeBridge.run RadixRAMTreeHost.gate(rename RadixRAMTreeHost.queue(@RadixRAMTreeEntry.bits U t))(RadixRAMTreeIngress.heap sy)(RadixRAMTreeIngress.heap orig)(RadixRAMTreeIngress.heap slots)o).
 { unfold RadixRAMTreeEntry.circuit,RadixRAMTreeBridge.run,RadixRAMTreeEntry.sink;
  cbn[graft place rename sub_graph sub_term map RadixRAMTreeEntry.stacktags RadixBackendStream.gates RadixBackendStream.push List.app fold_right];rewrite physical. rewrite ?queue_store;reflexivity. }
 rewrite <-B,<-P;unfold graft;apply graph_ext;intros [];cbn[RadixRAMTreeEntry.sink RadixRAMTreeLoop.ordinary rename sub_term map];now rewrite !loop_store,!queue_store.
Qed.
Definition spent {U:Set}b raw src hd c env a syn orig slots(o:term RadixRAMTreeHost.label U):=graft RadixRAMTreeHost.queue(fun _:unit=>o)(@RadixRAMTreeReclaim.start unit b(RadixRAMTreeReclaim.store raw)(RadixRAMTreeReclaim.store src)(RadixRAMTreeReclaim.store hd)(RadixRAMTreeReclaim.bits c)(RadixRAMTreeReclaim.store env)(RadixRAMTreeReclaim.bits a)(RadixRAMTreeReclaim.store syn)(RadixRAMTreeReclaim.store orig)(RadixRAMTreeReclaim.store slots)(var tt)).
Lemma spend {U:Set} k b raw src hd c env a sy orig slots(o:term RadixRAMTreeHost.label U):RadixBackendWire.path RadixRAMTreeHost.pos(RadixRAMTreeHost.table k)
 (graft lp(fun _:unit=>close o)(RadixRAMTreeLoop.final b(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)(RadixRAMTreeLoop.ordinary(RadixRAMTreeLoop.store sy)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store slots))(node(RadixRAMTreeLoop.New RadixRAMTreeLoop.Keep)[RadixRAMTreeLoop.word c;RadixRAMTreeLoop.store env;RadixRAMTreeLoop.word a;var tt])))2 2(spent b raw src hd c env a sy orig slots o).
Proof. pose proof(@RadixRAMTreeLoop.finish unit b(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)(RadixRAMTreeLoop.word c)(RadixRAMTreeLoop.store env)(RadixRAMTreeLoop.word a)(RadixRAMTreeLoop.store sy)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store slots)(var tt))as P;
 pose proof(@RadixOrdinaryLift.active _ _ unit U lp(fun _:unit=>close o)RadixRAMTreeLoop.pos RadixRAMTreeHost.pos RadixRAMTreeLoop.table(RadixRAMTreeHost.table k)loop_pos(loop_hit k)_ _ _ _ P)as F0;
 unfold spent,RadixRAMTreeReclaim.start;cbn[graft place rename sub_graph sub_term map];rewrite !queue_word,!queue_store;unfold RadixRAMTreeLoop.power in F0;cbn[graft place rename sub_graph sub_term map]in F0;rewrite !loop_word,!loop_store in F0;exact F0. Qed.
Definition answer {A:Set}b(o:term RadixRAMTreeHost.label A):=equation(rename RadixRAMTreeHost.queue(@RadixRAMTreeReclaim.bits A(if b:bool then [true]else [])))o.
Theorem reclaim {U:Set} k b raw src hd c env a sy orig slots(o:term RadixRAMTreeHost.label U):let g:=spent b raw src hd c env a sy orig slots o in exists d,RadixBackendWire.path RadixRAMTreeHost.pos(RadixRAMTreeHost.table k)g d d(answer b o) /\ d<=2+2*size g.
Proof. intro g;destruct(@RadixRAMTreeReclaim.reclaimed unit b raw src hd c env a sy orig slots(var tt))as[n[P Cost]];pose proof(@RadixOrdinaryLift.active _ _ unit U RadixRAMTreeHost.queue(fun _:unit=>o)RadixRAMTreeReclaim.pos RadixRAMTreeHost.pos RadixRAMTreeReclaim.table(RadixRAMTreeHost.table k)RadixRAMTreeHost.queue_pol(RadixRAMTreeHost.queue_hit k)_ _ _ _ P)as Done;
 exists n;split;[unfold answer,RadixRAMTreeReclaim.bit in *;cbn [graft place rename sub_graph sub_term map]in Done;rewrite queue_word in Done;exact Done|];unfold g,spent,graft;rewrite RadixPositiveSpace.graph_size,allocation;cbn[RadixRAMTreeReclaim.start size agents fold_right map]in Cost|-*;lia. Qed.
Print Assumptions reclaim.
