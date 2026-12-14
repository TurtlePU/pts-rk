From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector PRAMPortData RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactMachine RadixRAMCompactMeasured RadixRAMTreeEntry.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition measured w ws t g:=RadixRAMCompactMeasured.measured w ws(var tt)g /\
 exists u,RadixBackendWire.path RadixRAMRequests.pos RadixRAMRequests.table(@RadixRAMRequestFlow.input unit false t(var tt))u u g /\u<=2100*(length ws+1)*(w+1).
Section Intake.
Variable b:nat.
Local Abbreviation T:=(@RadixCompactMachine.label b).
Local Abbreviation phase:=(@RadixCompactMachine.phase b).
Local Abbreviation pos:=(@RadixCompactMachine.pos b).
Local Abbreviation rules:=(@RadixCompactMachine.table b).
Definition embed s:=@RadixCompactMachine.jobs b(RadixCompactHost.tree(RadixRAMTreeLoop.job s)).
Lemma sign x:pos(embed x)=RadixRAMRequests.pos x.
Proof. change(@RadixCompactBase.pos b(@RadixCompactBase.front b(RadixCompactHost.tree(RadixRAMTreeLoop.job x)))=RadixRAMRequests.pos x).
 rewrite RadixCompactBase.right_pos;apply RadixCompactHostBase.tree_pos. Qed.
Lemma active x y z:RadixRAMRequests.table x y=Some z->rules(embed x)(embed y)=Some(place embed z).
Proof. intro E;assert(R:RadixRAMTreeLoop.table(RadixRAMTreeLoop.job x)(RadixRAMTreeLoop.job y)=Some(place RadixRAMTreeLoop.job z)).
 { unfold RadixRAMTreeLoop.job;rewrite RadixRAMTreeRuns.ans_rules,RadixRAMRankAnswer.inherited,E;cbn[option_map];now rewrite place_twice. }
 pose proof(@RadixCompactHost.tree_hit b _ _ _ R)as H0;pose proof(@RadixCompactMachine.backend_hit b _ _ _ H0)as Q;now rewrite !place_twice in Q. Qed.
Lemma bit h:embed(RadixRAMTreeEntry.mem(RadixRAMTrie.I.hd h))=@RadixCompactMachine.movement b(RadixRAMTreeRecode.Output h).
Proof. change(@RadixCompactMachine.jobs b(RadixCompactHost.tree(RadixRAMTreeRuns.trie(RadixRAMTrie.hd h)))=@RadixCompactMachine.movement b(RadixRAMTreeRecode.Output h));unfold RadixRAMTreeRuns.trie;rewrite RadixCompactHost.share.
 unfold RadixCompactMachine.jobs,RadixCompactMachine.engine,RadixCompactMachine.movement,RadixCompactMachine.recode;
 let rhs:=match goal with |- _ = ?rhs => constr:(rhs) end in
 change(@RadixCompactMachine.old b(RadixCompactRecodeHost.Old(@RadixCompactBase.front b(RadixCompactBase.pin(RadixCompactCommon.Memory(RadixRAMTrie.hd h)))))=rhs);
 rewrite @RadixCompactBase.shared by (destruct h;reflexivity);reflexivity. Qed.
Lemma literal {A:Set} t(o:term T A):
 sub_term(fun _:unit=>o)(rename embed(@RadixRAMTreeEntry.literal unit t))=
 @RadixCompactHandoffRun.bank T A(@RadixCompactMachine.movement b)RadixRAMTreeRecode.Output t.
Proof. unfold RadixRAMTreeEntry.literal,RadixCompactHandoffRun.bank;induction t;cbn[datum sub_term rename map];rewrite bit,?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Definition inlet {A:Set} t(o:term T A):=equation(node(phase(RadixCompactHandoffPorts.Existing RadixCompactHandoffPorts.NativeReady))
 [@RadixCompactHandoffRun.bank T A(@RadixCompactMachine.movement b)RadixRAMTreeRecode.Output t])
 (RadixCompactHandoffRun.stack phase o).
Lemma activated {A:Set} t(o:term T A):
 graft embed(fun _:unit=>o)(@RadixRAMRequestFlow.input unit false t(var tt))=inlet t o.
Proof. rewrite RadixRAMTreeEntry.raw_input;unfold RadixRAMTreeEntry.entry;cbn[graft place rename sub_graph sub_term map];rewrite literal;reflexivity. Qed.
Theorem run {A:Set} w ws t(o:term T A):let q:=length ws in let h:=Nat.log2_up q in q<2^w->Forall(fun x:list bool=>length x=w)ws->
 regular h t->NetWords.words t=map NetBits.stream ws++repeat Blank(2^h-q)->
 exists g d,RadixBackendWire.path pos rules(inlet t o)d d(graft embed(fun _:unit=>o)g) /\
 measured w ws t g /\d<=2100*(q+1)*(w+1).
Proof. intros q h Q Width Reg Words;destruct(@RadixRAMCompactMeasured.compact_bank unit w ws t(var tt)Q Width Reg Words)as[g[d[P[M C]]]];
 exists g,d;split;[rewrite <-activated;apply(@RadixPortUnion.grafted _ _ unit A embed(fun _:unit=>o)RadixRAMRequests.pos pos RadixRAMRequests.table rules sign active _ _ _ _ P)|split;[split;[exact M|exists d;auto]|exact C]]. Qed.
End Intake.
Print Assumptions run.
