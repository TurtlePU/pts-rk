From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd ClosedTarget CompactMachine CompactScope CompactRecords RAMPlacement RecordRequests RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixCompactSharedRead RadixCompactHostWords RadixCompactSockets RadixRAMCompactScalarRun RadixRAMTreeBorrow RadixRAMTreeExecution.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Notation H:=RadixCompactHost.label. Local Notation stage:=RadixCompactHost.stage. Local Notation tree:=RadixCompactHost.tree. Local Notation kw:=RadixCompactHostWords.word. Local Notation db:=RadixCompactHostWords.store.
Local Notation pos:=RadixCompactHost.pos. Local Notation table:=RadixCompactHost.table.
Section Case.
Variable cap:nat.
Context {U:Set}.
Variables(w:nat)(rs:list RadixRAMTrie.I.entry)(raw src hd:RadixRAMTrie.trie)(ps:list(list bool))(f:library).
Let xs:=map RadixBackendIndexed.decoded rs.
Hypothesis indexed:RadixRAMTreeScalar.banks w rs raw src hd ps f.
Variables(ord pool org slot:term H U)(count:list bool)(acc tail o:term H U).
Let thunk:=RadixCompactSharedRead.classify ord pool org slot count acc tail o.
Local Notation office:=RadixCompactSharedRead.office.
Local Notation plain:=RadixCompactHostWords.wired_word. Local Notation stored:=RadixCompactHostWords.wired_store.
Definition rank p d:=equation(office RadixCompactListRules.Raw[kw d])(node(tree(RadixRAMTreeLoop.Old(RadixRAMDispatch.New RadixRAMDispatch.RankOnly)))[db raw;db src;db hd;kw p;thunk]).
Definition field k p x y d:term H U:=office(RadixCompactListRules.Borrow(RadixCompactSockets.kind_at k))[db raw;db src;db hd;kw p;kw x;kw y;office RadixCompactListRules.Raw[kw d]].
Definition seen g p d:=if RadixRAMDispatch.simple(RadixRAMSource.shape g)then rank p d else equation(field(RadixRAMSource.shape g)p(RadixRAMSource.first g)(RadixRAMSource.second g)d)thunk.
Lemma label_eq k:stage(RadixCompactListRules.X(RadixCompactListRules.Borrow(RadixCompactSockets.kind_at k)))=tree(RadixRAMTreeLoop.Old(RadixRAMDispatch.New(RadixRAMDispatch.Borrow k))).
Proof. destruct k;reflexivity. Qed.
Lemma read c p d:RadixRAMCompactItems.source_ok xs f(number p)c->RadixRAMRequestRows.sized w p->exists g n,
 RadixBackendWire.path pos(table cap)(RadixCompactSharedRead.request raw src hd ord pool org slot count acc tail o p d)n n(seen g p d)/\RadixRAMSource.width w g /\ RadixRAMSource.read_desc(number p)g=source xs(RadixRAMTreeFacts.dtab xs f)(number p) /\ n<=11*w+16.
Proof. intros Good Wide;destruct(@RadixRAMCompactScalarRun.resolve_loop unit w rs raw src hd ps f c p(RadixRAMTreeLoop.kind_target(RadixRAMDispatch.single d))(var tt)indexed Good Wide)as[g[n[P[Width[Law Bound]]]]];
 pose proof(@RadixOrdinaryLift.active _ _ unit U tree(fun _=>thunk)RadixRAMTreeLoop.pos pos RadixRAMTreeLoop.table(table cap)RadixCompactHost.tree_pos(@RadixCompactHost.tree_hit cap)_ _ _ _ P)as Run;exists g,n;split;[|tauto];unfold RadixRAMTreeBorrow.quote,seen in *;destruct(RadixRAMDispatch.simple(RadixRAMSource.shape g));unfold RadixRAMTreeLoop.resolve,RadixRAMTreeBorrow.rank,RadixRAMTreeBorrow.borrow in Run;
 cbn[graft place sub_graph rename sub_term map RadixRAMTreeLoop.kind_target RadixRAMTreeLoop.raw]in Run;rewrite !plain,!stored in Run;[exact Run|unfold field,office;rewrite label_eq;exact Run]. Qed.
Lemma number_rank c p d val g:RadixRAMCompactItems.source_ok xs f(number p)c->placed xs(number d)(raw_node val)->RadixRAMRequestRows.sized w p->RadixRAMRequestRows.sized w d->RadixRAMSource.read_desc(number p)g=source xs(RadixRAMTreeFacts.dtab xs f)(number p)->RadixRAMDispatch.simple(RadixRAMSource.shape g)=true->
 exists n,RadixBackendWire.path pos(table cap)(rank p d)n n(RadixCompactSharedRead.result raw src hd ord pool org slot count acc tail o(RadixRAMTreeExecution.wants rs f p(RadixRAMDispatch.single d))) /\ n<=1+RadixRAMTreeCosts.rank_weight c*(143*w+278).
Proof. intros Good At P D Law Kind;destruct(@RadixRAMCompactScalarRun.ranked_raw unit w rs raw src hd ps f c p d val g(var tt)indexed Good At P D Law Kind)as[n[Run Cost]];
 pose proof(@RadixOrdinaryLift.active _ _ unit U RadixCompactHostWords.dispatch(fun _=>thunk)RadixRAMDispatch.pos pos RadixRAMDispatch.table(table cap)RadixCompactHostWords.dispatch_pos(@RadixCompactHostWords.dispatch_hit cap)_ _ _ _ Run)as Step;exists n;split;[|exact Cost];cbn [graft place sub_graph rename sub_term map RadixRAMDispatch.act RadixRAMDispatch.ranked RadixRAMDispatch.target RadixRAMDispatch.result fst snd]in Step;rewrite !RadixCompactHostWords.dispatch_word,!RadixCompactHostWords.dispatch_store in Step;exact Step. Qed.
Lemma pass k p x y d:k<>RadixRAMSource.Applied->RadixBackendWire.path pos(table cap)(equation(field k p x y d)thunk)1 1(equation(field k p x y d)(office RadixCompactListRules.ScalarCase[ord;RadixCompactSharedRead.after pool org slot count acc tail o])).
Proof. destruct k;intro K;try contradiction;apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. Qed.
End Case.
Print Assumptions read.
Print Assumptions number_rank.
