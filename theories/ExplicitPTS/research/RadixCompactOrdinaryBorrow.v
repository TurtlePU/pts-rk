From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd ClosedTarget CompactMachine CompactScope CompactRecords RAMLayout RAMPlacement RecordRequests RecordDecision RecordContents RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixCompactOrdinaryActions RadixCompactHostWords RadixCompactHost RadixRAMTreeBorrow RadixRAMTreeExecution RadixRAMTreeRuns RadixRAMTreeLoop.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Notation H:=RadixCompactHost.label.
Local Notation tree:=RadixCompactHost.tree.
Local Notation word:=RadixCompactHostWords.word.
Local Notation store:=RadixCompactHostWords.store.
Local Notation pos:=RadixCompactHost.pos.
Local Notation tab:=RadixCompactHost.table.
Section File.
Variable cap:nat.
Variables(rs:list RadixRAMTrie.I.entry)(f:library)(x:RadixOperandForest.ast)(w:nat)(m:RadixRAMTrie.trie)(rows:list RadixInternKeys.row)(ids:list(list bool))(syn raw src hd:RadixRAMTrie.trie).
Let xs:=map RadixRAMTrie.I.decoded rs.
Let orig:=RadixOrdinaryJobAccess.aliases w x f. Let sites:=RadixOrdinaryJobAccess.positions w x f rows.
Hypotheses(original:xs=emit 0(library_node f)[])(capacity:length rs<2^w)(live:RadixOrdinaryJobAccess.maintains xs w f x m rows ids syn).
Context {U:Set}.
Local Abbreviation use:=(node(tree(RadixRAMTreeLoop.New RadixRAMTreeLoop.Ordinary))[store syn;store orig;store sites]:term H U).
Definition borrowed p g q(o:term H U):=equation(node(tree(RadixRAMTreeLoop.Old(RadixRAMDispatch.New(RadixRAMDispatch.Borrow(RadixRAMSource.shape g)))))[store raw;store src;store hd;word p;word(RadixRAMSource.first g);word(RadixRAMSource.second g);node(tree(RadixRAMTreeLoop.Old(RadixRAMDispatch.New RadixRAMDispatch.Raw)))[word q]])(node(tree(RadixRAMTreeLoop.New RadixRAMTreeLoop.Case))[use;o]).
Definition answered b(o:term H U):=equation(node(tree(RadixRAMTreeLoop.New(RadixRAMTreeLoop.One b)))[store raw;store src;store hd;use])o.
Theorem closed_target p c g q t(o:term H U):RadixRAMCompactItems.source_ok xs f(number p)c->RadixRAMSource.width w g->RadixRAMSource.read_desc(number p)g=RecordRequests.source xs(RadixRAMTreeFacts.dtab xs f)(number p)->RadixRAMDispatch.simple(RadixRAMSource.shape g)=false->
 RadixRAMSource.shape g<>RadixRAMSource.Applied->RadixRAMRequestRows.sized w p->RadixRAMRequestRows.sized w q->placed xs(number q)(CompactRecords.raw_node t)->closed 0(ordinary(contents_at xs)(number q))->exists n,
 RadixBackendWire.path pos(tab cap)(borrowed p g q o)n n(answered(RadixRAMTreeExecution.wants rs f p(RadixRAMDispatch.single q))o)/\n<=1300*(w+1).
Proof. intros Source Wide Law Non N P Q Site Closed;set(d:=RadixRAMDispatch.single q);set(pkt:=fun _:unit=>o);set(store0:=@RadixRAMTreeLoop.store unit);set(kind:=RadixRAMSource.shape g);set(use0:=RadixRAMTreeLoop.ordinary(store0 syn)(store0 orig)(store0 sites)).
 destruct(@RadixRAMTreeBorrow.release unit p(RadixRAMTreeLoop.word(RadixRAMSource.first g))(RadixRAMTreeLoop.word(RadixRAMSource.second g))kind d(store0 raw)(store0 src)(store0 hd)(store0 syn)(store0 orig)(store0 sites)(var tt))as[i[Op C]].
 pose proof(@RadixOrdinaryLift.active _ _ unit U tree pkt RadixRAMTreeLoop.pos pos RadixRAMTreeLoop.table(tab cap)RadixCompactHost.tree_pos(@RadixCompactHost.tree_hit cap)_ _ _ _ Op)as Start.
 destruct(@RadixCompactOrdinaryActions.borrow cap rs f x w m rows ids syn original capacity live unit U pkt p c g d(ClosedTarget.size t)(node(RadixRAMTreeLoop.New RadixRAMTreeLoop.Return)[store0 raw;store0 src;store0 hd;var tt])Source Wide Law Non Q ltac:(now exists t))as[j[Body[_ Bound]]];specialize(Bound q eq_refl N Closed);set(v:=RadixRAMTreeExecution.wants rs f p d).
 pose proof(@RadixRAMTreeLoop.restore unit v(store0 raw)(store0 src)(store0 hd)(store0 syn)(store0 orig)(store0 sites)(var tt))as Restore;
 pose proof(@RadixOrdinaryLift.active _ _ unit U tree pkt RadixRAMTreeLoop.pos pos RadixRAMTreeLoop.table(tab cap)RadixCompactHost.tree_pos(@RadixCompactHost.tree_hit cap)_ _ _ _ Restore)as Ended.
 assert(E0:graft tree pkt(RadixRAMTreeBorrow.borrow kind(store0 raw)(store0 src)(store0 hd)(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word(RadixRAMSource.first g))(RadixRAMTreeLoop.word(RadixRAMSource.second g))(RadixRAMTreeLoop.kind_target d)(RadixRAMTreeRuns.ret use0(var tt)))=borrowed p g q o).
 { unfold RadixRAMTreeBorrow.borrow,RadixRAMTreeRuns.ret,use0,RadixRAMTreeLoop.ordinary,store0,d,RadixRAMTreeLoop.kind_target,RadixRAMTreeLoop.raw,graft,borrowed;cbn [place rename sub_graph sub_term map];now rewrite !RadixCompactOrdinaryActions.tree_s,!RadixCompactOrdinaryActions.tree_w. }
 assert(E1:graft tree pkt(RadixRAMTreeLoop.out v(store0 raw)(store0 src)(store0 hd)use0(var tt))=answered v o).
 { unfold RadixRAMTreeLoop.out,use0,RadixRAMTreeLoop.ordinary,answered,store0,graft;cbn[place rename sub_graph sub_term map];now rewrite !RadixCompactOrdinaryActions.tree_s. }
 exists(i+(j+1));split;[rewrite <-E0,<-E1;eapply RadixBackendWire.link;[exact Start|];eapply RadixBackendWire.link;[exact Body|exact Ended]|destruct P;nia]. Qed.
End File.
Print Assumptions closed_target.
