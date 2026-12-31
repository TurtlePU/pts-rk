From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixBackendStream RadixRAMRequestFlow RadixRAMRequests RadixRAMPrepared RadixRAMSpine RadixRAMBuild RadixRAMTrie RadixRAMTreeLoop RadixRAMTreeReclaim RadixRAMRankAnswer RadixRAMDispatch RadixRAMTreeRuns.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition mem s:=RadixRAMRequestFlow.prep(RadixRAMPrepared.zlib(RadixRAMBuild.ind s)).
Definition literal {A:Set} t:=@datum RadixRAMRequests.label(fun h=>mem(I.hd h)) A(fun _=>node(mem(I.hd NetWords.E))[])t.
Definition stacktags mode:=map mem(RadixBackendStream.gates mode)++[RadixRAMRequestFlow.prep(RadixRAMPrepared.zlib(RadixRAMBuild.New RadixRAMBuild.Open));RadixRAMRequestFlow.prep(RadixRAMPrepared.New RadixRAMPrepared.Open);RadixRAMRequests.New RadixRAMRequests.Open].
Definition entry {A:Set} mode bank(o:term RadixRAMRequests.label A):=equation(node(mem RadixBackendStream.native_ready)[bank])(RadixBackendStream.push(stacktags mode)o).
Lemma raw_datum {A:Set} t(o:term RadixRAMRequests.label A):sub_term(fun _:unit=>node(RadixRAMRequests.New RadixRAMRequests.Open)[o])(rename RadixRAMRequestFlow.prep(sub_term(fun _:unit=>node(RadixRAMPrepared.New RadixRAMPrepared.Open)[var tt])(rename RadixRAMPrepared.zlib(sub_term(fun _:unit=>node(RadixRAMBuild.New RadixRAMBuild.Open)[var tt])(rename RadixRAMBuild.ind(@RadixBackendStream.lit unit t))))))=literal t.
Proof. unfold RadixBackendStream.lit,literal;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma raw_input {A:Set} mode t(o:term RadixRAMRequests.label A):RadixRAMRequestFlow.input mode t o=entry mode(literal t)o.
Proof. unfold RadixRAMRequestFlow.input,RadixRAMPrepared.bank,RadixRAMBuild.bank;rewrite RadixBackendStream.installed;cbn[graft place rename sub_graph sub_term map];rewrite raw_datum;destruct mode;reflexivity. Qed.
Definition job s:=RadixRAMTreeReclaim.lift(RadixRAMTreeLoop.job s).
Definition sink {A:Set} synth origin positions(o:term RadixRAMTreeReclaim.label A):=node(RadixRAMTreeReclaim.lift(RadixRAMTreeLoop.New RadixRAMTreeLoop.Open))[node(RadixRAMTreeReclaim.lift(RadixRAMTreeLoop.New RadixRAMTreeLoop.Ordinary))[synth;origin;positions];node RadixRAMTreeReclaim.Close[o]].
Definition circuit {A:Set} mode t(o:term RadixRAMTreeReclaim.label A):=equation(node(job(mem RadixBackendStream.native_ready))[t])(RadixBackendStream.push(map job(stacktags mode))o).
Lemma job_rules x y:RadixRAMTreeReclaim.table(job x)(job y)=option_map(place job)(RadixRAMRequests.table x y).
Proof. unfold job;rewrite RadixRAMTreeReclaim.base_rules;unfold RadixRAMTreeLoop.job;rewrite RadixRAMTreeRuns.ans_rules,RadixRAMRankAnswer.inherited;destruct(RadixRAMRequests.table x y);[cbn[option_map];now rewrite !place_twice|reflexivity]. Qed.
Definition bits {A:Set} t:=@datum RadixRAMTreeReclaim.label(fun s=>RadixRAMTreeReclaim.trie(RadixRAMTrie.hd s)) A(fun _=>node(RadixRAMTreeReclaim.trie(RadixRAMTrie.hd NetWords.E))[])t.
Lemma literal_sub {A B:Set} t(f:A->term RadixRAMTreeReclaim.label B):sub_term f(rename job(@literal A t))=bits t.
Proof. unfold literal,bits;induction t;cbn[datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma activate {A:Set} mode t(o:term RadixRAMTreeReclaim.label A):graft job(fun _:unit=>o)(@RadixRAMRequestFlow.input unit mode t(var tt))=circuit mode(bits t)o.
Proof. rewrite raw_input;unfold entry;cbn[graft place rename sub_graph sub_term map];rewrite literal_sub;destruct mode;reflexivity. Qed.
Print Assumptions raw_input.
Print Assumptions activate.
