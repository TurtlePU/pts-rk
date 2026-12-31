From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd ClosedTarget CompactRecords RAMPlacement RAMDeclarations RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordRequests.
From PTSrk.ExplicitPTS.research Require RadixCompactHostWords RadixCompactApplied RadixCompactDomainDispatch RadixCompactListRules RadixCompactListSteps.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Notation H:=RadixCompactHost.label.
Local Notation stage:=RadixCompactHost.stage.
Local Notation tree:=RadixCompactHost.tree.
Local Notation word:=RadixCompactHostWords.word.
Local Notation store:=RadixCompactHostWords.store.
Local Notation pos:=RadixCompactHost.pos.
Local Notation tab:=RadixCompactHost.table.
Section File.
Variable cap:nat.
Context {U:Set}.
Local Notation t:=(@term H U).
Definition office s(xs:list t):=node(stage(RadixCompactListRules.X s))xs.
Definition gate s(xs:list t):=node(stage(RadixCompactListRules.C s))xs.
Variables (raw sc hd:RadixRAMTrie.trie)(ord pool org slots:t)(count:list bool)(acc tail o:t).
Local Notation raw_:=(@store U raw). Local Notation src_:=(@store U sc). Local Notation hd_:=(@store U hd).
Definition run q a:=equation q(gate RadixCompactListRules.Loop[raw_;src_;hd_;ord;word count;pool;org;slots;a;o]).
Definition shared arg:=gate RadixCompactListRules.Shared[word arg;tail;src_;hd_;ord;pool;org;slots;acc;o].
Definition after:=gate RadixCompactListRules.After[tail;word count;pool;org;slots;acc;o].
Definition classify:=gate RadixCompactListRules.Classify[ord;after].
Definition reply opt arg:=match opt with None=>equation(office RadixCompactListRules.DomainAbsent[raw_;word count])(shared arg)
 |Some d=>equation(office RadixCompactListRules.DomainPresent[raw_;word count;word d])(shared arg)end.
Theorem lookup w rs site id arg ty:let xs:=map RadixBackendIndexed.decoded rs in let q:=statement_address xs 0(number count)(number id)in
 RadixRAMBuild.registered w rs raw->Forall(RadixBackendIndexed.uniform w)rs->length count=w->length id=w->length rs<2^w->number id<number count->placed xs q(raw_node ty)->exists n,
 RadixBackendWire.path pos(tab cap)(run(office RadixCompactListRules.SharedJob[word site;word id;word arg;tail])acc)n n(reply(RadixCompactDomainRun.domain w q ty)arg) /\ n<=40*w+65+length site.
Proof. intros xs q Db Sized C I N Valid At;destruct(@RadixCompactDomainDispatch.inspect H stage RadixCompactHost.domain pos(tab cap) RadixCompactHost.stage_pos RadixCompactHost.domain_pos(@RadixCompactHost.stage_hit cap)(@RadixCompactHost.domain_rules cap) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl U src_ hd_ ord pool org slots acc tail o w rs raw count site id(word arg)ty Db Sized C I N Valid At)as[d[P Bound]];
 exists d;split;[|exact Bound];fold xs q in P;destruct(RadixCompactDomainRun.domain w q ty);unfold RadixCompactDomainDispatch.run,RadixCompactDomainDispatch.answer,RadixCompactDomainDispatch.lift,RadixCompactDomainDispatch.word,RadixCompactDomainDispatch.store in P;cbn [graft place sub_graph rename sub_term map RadixCompactListSteps.run RadixCompactListRules.loop RadixCompactListRules.c RadixCompactListRules.x RadixCompactDomainDispatch.v]in P;rewrite !RadixCompactHostWords.dom_word,!RadixCompactHostWords.dom_store in P;exact P. Qed.
Lemma absent arg:RadixBackendWire.path pos(tab cap)(reply None arg)(1+(1+length arg))(1+(1+length arg))(run tail(office(RadixCompactListRules.Guard false)[acc])).
Proof. cbn[reply];
 eapply RadixBackendWire.link with(h:=equation(word arg)(office RadixCompactListRules.Drop[tail;gate RadixCompactListRules.Loop[raw_;src_;hd_;ord;word count;pool;org;slots;office(RadixCompactListRules.Guard false)[acc];o]])).
 - apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
 - rewrite <-RadixCompactHostWords.pad_word;apply(@RadixCompactApplied.release H stage RadixCompactHost.domain RadixCompactHost.pad pos(tab cap)RadixCompactHost.domain_pos(@RadixCompactHost.domain_rules cap)eq_refl(fun h=>eq_refl)). Qed.
Definition request p dest:=equation(word p)(office RadixCompactListRules.Copy[office RadixCompactListRules.ReadSource[raw_;src_;hd_;office RadixCompactListRules.Raw[word dest];classify]]).
Lemma present p d:RadixBackendWire.path pos(tab cap)(reply(Some d)p)1 1(request p d).
Proof. apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. Qed.
Definition result b:=equation(office(RadixCompactListRules.ScalarResult b)[raw_;src_;hd_])classify.
Definition one b:=equation(office(RadixCompactListRules.One b)[raw_;src_;hd_;ord])after.
Lemma finish b:RadixBackendWire.path pos(tab cap)(one b)1 1(run tail(office(RadixCompactListRules.Guard b)[acc])).
Proof. destruct b;apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity. Qed.
Lemma simple b:RadixBackendWire.path pos(tab cap)(result b)2 2(run tail(office(RadixCompactListRules.Guard b)[acc])).
Proof. change 2 with(1+1);eapply RadixBackendWire.link with(h:=one b);[destruct b;apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|apply finish]. Qed.
End File.
Print Assumptions lookup.
