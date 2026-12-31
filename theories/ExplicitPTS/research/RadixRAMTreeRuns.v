From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords MarkedCursor ParallelJudgments RecordRequests RecordDecision FileBindings PhysicalHeads RecordContents PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeLoop RadixRAMTreeScalar RadixRAMTreeCosts RadixRAMTreeFacts RadixRAMDispatch RadixRAMRankAnswer RadixRAMRequests RadixRAMRequestRows RadixRAMRankPlan RadixRAMRankEval RadixRAMRankAccess RadixRAMSpine RadixRAMPrepared RadixRAMSourceBank RadixRAMSource RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma ans_rules p n:RadixRAMTreeLoop.table(RadixRAMTreeLoop.ans p)(RadixRAMTreeLoop.ans n)=option_map(place RadixRAMTreeLoop.ans)(RadixRAMRankAnswer.table p n).
Proof. unfold RadixRAMTreeLoop.ans;rewrite RadixRAMTreeLoop.inherited,RadixRAMDispatch.inherited;destruct(RadixRAMRankAnswer.table p n);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma cast_rules p n:RadixRAMTreeLoop.table(RadixRAMTreeLoop.cast p)(RadixRAMTreeLoop.cast n)=option_map(place RadixRAMTreeLoop.cast)(RadixRAMCast.table p n).
Proof. unfold RadixRAMTreeLoop.cast;rewrite RadixRAMTreeLoop.inherited,RadixRAMDispatch.bnd_rules,RadixRAMBindings.inherited;destruct(RadixRAMCast.table p n);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Definition trie s:=RadixRAMTreeLoop.Old(RadixRAMDispatch.bnd(RadixRAMBindings.tr s)).
Definition datum_w {A:Set} k:=rename trie(@RadixRAMTrie.word A k).
Definition mem {A:Set} t:=rename trie(@RadixRAMTrie.store A t).
Lemma loop_store {A:Set} t:@RadixRAMTreeLoop.store A t=mem t.
Proof. unfold RadixRAMTreeLoop.store,RadixRAMDispatch.store,RadixRAMRankAnswer.store,RadixRAMRequests.store,RadixRAMSpine.store,RadixRAMLocal.store,RadixRAMChild.store,RadixRAMBuild.store;rewrite !rename_twice;reflexivity. Qed.
Lemma trie_word {A B0:Set} k(s:A->term RadixRAMTreeLoop.label B0):sub_term s(rename trie(@RadixRAMTrie.word A k))=RadixRAMTreeLoop.word k.
Proof. induction k;[reflexivity|change(node(trie(RadixRAMTrie.hd(NetWords.Digit a)))[sub_term s(rename trie(@RadixRAMTrie.word A k))]=RadixRAMTreeLoop.word(a::k));now rewrite IHk]. Qed.
Lemma tw {A:Set} k:rename trie(@RadixRAMTrie.word A k)=RadixRAMTreeLoop.word k. Proof. induction k;[reflexivity|change(node(trie(RadixRAMTrie.hd(NetWords.Digit a)))[rename trie(@RadixRAMTrie.word A k)]=RadixRAMTreeLoop.word(a::k));now rewrite IHk]. Qed.
Lemma trie_store {A B0:Set} t(s:A->term RadixRAMTreeLoop.label B0):sub_term s(rename trie(@RadixRAMTrie.store A t))=RadixRAMTreeLoop.store t.
Proof. rewrite loop_store;unfold mem;induction t as[|[[c a]e]|l Il r Ir];cbn[RadixRAMTrie.store RadixRAMTrie.payload rename sub_term map];now rewrite ?trie_word,?tw,?Il,?Ir. Qed.
Lemma dw {A B0:Set} k(s:A->term RadixRAMTreeLoop.label B0):sub_term s(rename RadixRAMTreeLoop.Old(@RadixRAMDispatch.word A k))=RadixRAMTreeLoop.word k.
Proof. induction k;[reflexivity|change(node(trie(RadixRAMTrie.hd(NetWords.Digit a)))[sub_term s(rename RadixRAMTreeLoop.Old(@RadixRAMDispatch.word A k))]=RadixRAMTreeLoop.word(a::k));now rewrite IHk]. Qed.
Lemma ew {A B0:Set} k(s:A->term RadixRAMTreeLoop.label B0):sub_term s(rename RadixRAMTreeLoop.ans(@RadixRAMRankAnswer.word A k))=RadixRAMTreeLoop.word k.
Proof. induction k;[reflexivity|change(node(trie(RadixRAMTrie.hd(NetWords.Digit a)))[sub_term s(rename RadixRAMTreeLoop.ans(@RadixRAMRankAnswer.word A k))]=RadixRAMTreeLoop.word(a::k));now rewrite IHk]. Qed.
Lemma cw {A B0:Set} k(s:A->term RadixRAMTreeLoop.label B0):sub_term s(rename RadixRAMTreeLoop.cast(@RadixRAMCast.word A k))=RadixRAMTreeLoop.word k.
Proof. induction k;[reflexivity|change(node(trie(RadixRAMTrie.hd(NetWords.Digit a)))[sub_term s(rename RadixRAMTreeLoop.cast(@RadixRAMCast.word A k))]=RadixRAMTreeLoop.word(a::k));now rewrite IHk]. Qed.
Lemma es {A B0:Set} t(s:A->term RadixRAMTreeLoop.label B0):sub_term s(rename RadixRAMTreeLoop.ans(@RadixRAMRankAnswer.store A t))=RadixRAMTreeLoop.store t.
Proof. unfold RadixRAMRankAnswer.store,RadixRAMRequests.store,RadixRAMSpine.store,RadixRAMLocal.store,RadixRAMChild.store,RadixRAMBuild.store;rewrite !rename_twice;apply trie_store. Qed.
Lemma ds {A B0:Set} t(s:A->term RadixRAMTreeLoop.label B0):sub_term s(rename RadixRAMTreeLoop.Old(@RadixRAMDispatch.store A t))=RadixRAMTreeLoop.store t.
Proof. unfold RadixRAMDispatch.store;rewrite rename_twice;apply es. Qed.
Lemma cs {A B0:Set} t(s:A->term RadixRAMTreeLoop.label B0):sub_term s(rename RadixRAMTreeLoop.cast(@RadixRAMCast.store A t))=RadixRAMTreeLoop.store t.
Proof. unfold RadixRAMCast.store,RadixRAMCursor.store,RadixRAMPaths.store,RadixRAMLiteral.store,RadixRAMLocal.store,RadixRAMChild.store,RadixRAMBuild.store;rewrite !rename_twice;apply trie_store. Qed.
Definition ret {A:Set} use(o:term RadixRAMTreeLoop.label A):=node(RadixRAMTreeLoop.New RadixRAMTreeLoop.Case)[use;o].
Definition pathret {A:Set} src hd use(o:term RadixRAMTreeLoop.label A):=node(RadixRAMTreeLoop.New RadixRAMTreeLoop.Path)[src;hd;use;o].
Definition raw_rank {A:Set} m src hd p q(o:term RadixRAMTreeLoop.label A):=equation p(node(RadixRAMTreeLoop.ans(RadixRAMRankAnswer.elib(RadixRAMRankEval.row Rows.Copy)))[node(RadixRAMTreeLoop.ans(RadixRAMRankAnswer.elib(RadixRAMRankEval.New RadixRAMRankEval.Save)))[m;src;hd;node(RadixRAMTreeLoop.ans(RadixRAMRankAnswer.New RadixRAMRankAnswer.WantRaw))[q;o]]]).
Definition answer {A:Set} b m src hd(o:term RadixRAMTreeLoop.label A):=equation(node(RadixRAMTreeLoop.ans(RadixRAMRankAnswer.New(RadixRAMRankAnswer.Result b)))[m;src;hd])o.
Lemma result_one {A:Set} b m src hd use(o:term RadixRAMTreeLoop.label A):RadixBackendWire.path RadixRAMTreeLoop.pos RadixRAMTreeLoop.table(answer b m src hd(ret use o))1 1(RadixRAMTreeLoop.out b m src hd use o).
Proof. apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. Qed.
Theorem sort {A:Set} w rs raw src hd ps f c p use(o:term RadixRAMTreeLoop.label A):let xs:=map I.decoded rs in RadixRAMTreeScalar.banks w rs raw src hd ps f->RadixRAMTreeCosts.source_ok xs f(number p)c->RadixRAMRequestRows.sized w p->exists n,
 RadixBackendWire.path RadixRAMTreeLoop.pos RadixRAMTreeLoop.table(RadixRAMTreeLoop.sort(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)(RadixRAMTreeLoop.word p)(ret use o))n n(RadixRAMTreeLoop.out(RadixRAMTreeFacts.truth xs f(sort_test(number p)))(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)use o)/\n<=RadixRAMTreeCosts.rank_weight c*(143*w+278)+1.
Proof. intros xs B X P;destruct(@RadixRAMTreeScalar.sort unit w rs raw src hd ps f c p(var tt)B X P)as[n[R K]];pose proof(@RadixBackendWire.transferred _ _ _ _ RadixRAMTreeLoop.ans(fun _:unit=>ret use o)RadixRAMRankAnswer.pos RadixRAMTreeLoop.pos RadixRAMRankAnswer.table RadixRAMTreeLoop.table(fun _=>eq_refl)ans_rules _ _ _ _ R)as G;
 cbn[RadixRAMRankAnswer.run RadixRAMRankAnswer.out RadixRAMRankAnswer.request graft place rename sub_graph sub_term map]in G;rewrite !es,ew in G;exists(n+1);split;[eapply RadixBackendWire.link;[exact G|apply result_one]|lia]. Qed.
Theorem inline {A:Set} w rs raw src hd ps f c p q t g use(o:term RadixRAMTreeLoop.label A):let xs:=map I.decoded rs in RadixRAMTreeScalar.banks w rs raw src hd ps f->RadixRAMTreeCosts.source_ok xs f(number p)c->placed xs(number q)(CompactRecords.raw_node t)->
 RadixRAMRequestRows.sized w p->RadixRAMRequestRows.sized w q->RadixRAMSource.read_desc(number p)g=RecordRequests.source xs(RadixRAMTreeFacts.dtab xs f)(number p)->RadixRAMDispatch.simple(RadixRAMSource.shape g)=true->exists n,
 RadixBackendWire.path RadixRAMTreeLoop.pos RadixRAMTreeLoop.table(raw_rank(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word q)(ret use o))n n(RadixRAMTreeLoop.out(RadixRAMTreeFacts.truth xs f(type_test(number p)inline_field(single(raw_at(number q)))))(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)use o)/\n<=RadixRAMTreeCosts.rank_weight c*(143*w+278)+1.
Proof. intros xs B X Y P Q Law Kind;destruct(@RadixRAMTreeScalar.inline unit w rs raw src hd ps f c p q t g(var tt)B X Y P Q Law Kind)as[n[R K]];pose proof(@RadixBackendWire.transferred _ _ _ _ RadixRAMTreeLoop.ans(fun _:unit=>ret use o)RadixRAMRankAnswer.pos RadixRAMTreeLoop.pos RadixRAMRankAnswer.table RadixRAMTreeLoop.table(fun _=>eq_refl)ans_rules _ _ _ _ R)as G;
 cbn[RadixRAMRankAnswer.run RadixRAMRankAnswer.out RadixRAMRankAnswer.request graft place rename sub_graph sub_term map]in G;rewrite !es,!ew in G;exists(n+1);split;[eapply RadixBackendWire.link;[exact G|apply result_one]|lia]. Qed.
Theorem paths {A:Set} w rs raw src hd ps f p q l r use(o:term RadixRAMTreeLoop.label A):let xs:=map I.decoded rs in RadixRAMTreeScalar.banks w rs raw src hd ps f->placed xs(number p)(trail_node l)->placed xs(number q)(trail_node r)->
 RadixRAMRequestRows.sized w p->RadixRAMRequestRows.sized w q->exists n,RadixBackendWire.path RadixRAMTreeLoop.pos RadixRAMTreeLoop.table(RadixRAMTreeLoop.paths(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word q)(pathret(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)use o))n n
 (RadixRAMTreeLoop.out(RadixRAMTreeFacts.truth xs f(path_test(number p)(number q)))(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)use o)/\n<=(nodes(trail_node l)+nodes(trail_node r)+1)*(1300*w+2600)+1.
Proof. intros xs B X Y P Q;destruct(@RadixRAMTreeScalar.paths unit w rs raw src hd ps f p q l r(var tt)B X Y P Q)as[n[R K]];pose proof(@RadixBackendWire.transferred _ _ _ _ RadixRAMTreeLoop.cast(fun _:unit=>pathret(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)use o)RadixRAMCast.pos RadixRAMTreeLoop.pos RadixRAMCast.table RadixRAMTreeLoop.table(fun _=>eq_refl)cast_rules _ _ _ _ R)as G;
 cbn[RadixRAMCast.start RadixRAMCast.verdict graft place rename sub_graph sub_term map]in G;rewrite !cs,!cw in G;exists(n+1);split;[eapply RadixBackendWire.link;[exact G|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|lia]. Qed.
Print Assumptions sort.
Print Assumptions inline.
Print Assumptions paths.
