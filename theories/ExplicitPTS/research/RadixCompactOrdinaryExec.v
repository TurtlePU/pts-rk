From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector ClosedTarget CompactMachine CompactScope CompactRecords RAMLayout RAMPlacement RecordRequests RecordDecision RecordContents RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixCompactOrdinaryActions RadixCompactHostWords RadixCompactHost RadixCompactAccum RadixCompactScalarFrame RadixCompactGuardMeaning RadixRAMCompactScalarMeasured RadixRAMCompactItems RadixRAMTreeExecution RadixRAMTreeLoop RadixRAMTreeRuns RadixRAMTrie RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Notation H:=RadixCompactHost.label.
Local Notation tree:=RadixCompactHost.tree.
Local Notation stage:=RadixCompactHost.stage.
Local Notation pos:=RadixCompactHost.pos.
Local Notation tab:=RadixCompactHost.table.
Local Notation word:=RadixCompactHostWords.word.
Local Notation store:=RadixCompactHostWords.store.
Local Notation job:=RadixRAMRequests.job.
Definition guard b:=RadixCompactListRules.X(RadixCompactListRules.Guard b).
Definition applied cl:=RadixCompactHost.row(RadixPoolEmit.Applied cl).
Section Wires.
Context {U:Set}.
Local Notation T:=(term H U).
Definition ord syn orig sites:T:=node(tree(RadixRAMTreeLoop.New RadixRAMTreeLoop.Ordinary))[store syn;store orig;store sites].
Definition suspended(t n p g s a:T):=node(stage(RadixCompactListRules.C RadixCompactListRules.Resume))[t;n;p;g;s;a].
Definition packet(j:job(list bool))(t:T):=RadixCompactAccum.item stage word j t.
Variables(raw src hd syn orig sites:RadixRAMTrie.trie).
Local Abbreviation use:=(ord syn orig sites).
Definition engine b(q o:T):=equation q(node(tree(RadixRAMTreeLoop.New(RadixRAMTreeLoop.Loop b)))[store raw;store src;store hd;use;o]).
Definition native_use:=@RadixRAMTreeLoop.ordinary T(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store sites).
Local Abbreviation put:=(fun x:T=>x).
Local Abbreviation draw:=(fun t:term RadixRAMTreeLoop.label T=>sub_term put(rename tree t)).
Lemma badge j t:draw(RadixCompactScalarFrame.packet j(var t))=packet j t.
Proof. destruct j;unfold packet,RadixCompactScalarFrame.packet,RadixCompactAccum.item,RadixCompactAccum.x;
 cbn[RadixRAMRequests.fields_of RadixRAMRequests.tag RadixCompactAccum.tag List.app map rename sub_term];rewrite !RadixCompactOrdinaryActions.tree_w;reflexivity. Qed.
Lemma rendered b(q o:term RadixRAMTreeLoop.label T):graft tree put(RadixRAMTreeLoop.loop b q(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)native_use o)=engine b(draw q)(draw o).
Proof. unfold graft,engine,RadixRAMTreeLoop.loop,native_use,RadixRAMTreeLoop.ordinary,ord;cbn[place rename sub_graph sub_term map];now rewrite !RadixCompactOrdinaryActions.tree_s. Qed.
Variables(cap:nat)(count pool org slots:T).
Local Abbreviation run:=(RadixCompactAccum.run stage(store raw)(store src)(store hd)use count pool org slots).
Local Abbreviation next t a:=(suspended t count pool org slots a).
Lemma wake j t a o:RadixRAMRequests.tag j<>RadixRAMRequests.JShared->RadixBackendWire.path pos(tab cap)(run(packet j t)a o)1 1(engine true(packet j(next t a))o).
Proof. intro Good;destruct j as[p|p q|p l r|p q|p q|owner id arg];try solve[exfalso;apply Good;reflexivity].
 all:lazymatch goal with |- RadixBackendWire.path _ _ (_ (packet ?job _) _ _) _ _ _=>
 let k:=eval cbv [RadixCompactAccum.tag RadixRAMRequests.tag] in (RadixCompactAccum.tag(RadixRAMRequests.tag job)) in
 lazymatch k with RadixCompactListRules.Job ?work=>
 let fs:=constr:(map (@RadixCompactHostWords.word U)(RadixRAMRequests.fields_of job))in
 pose proof(@RadixCompactListSteps.scalar_start T(var(store raw))(var(store src))(var(store hd))(var use)(var count)(var pool)(var org)(var slots)(var a)(var o)work(map (@var RadixCompactListRules.label T)fs)(var t)eq_refl)as P end end.
 all:exact(@RadixOrdinaryLift.active _ _ T U stage put RadixCompactListRules.pos pos RadixCompactListRules.table(tab cap) RadixCompactHost.stage_pos(@RadixCompactHost.stage_hit cap)_ _ _ _ P). Qed.
Lemma restore b t a o:RadixBackendWire.path pos(tab cap)(engine b(next t a)o)1 1(run t(node(stage(guard b))[a])o).
Proof. pose proof(@RadixCompactListSteps.scalar_return T(var(store raw))(var(store src))(var(store hd))(var use)(var count)(var pool)(var org)(var slots)(var a)(var o)b(var t))as P;
 exact(@RadixOrdinaryLift.active _ _ T U stage put RadixCompactListRules.pos pos RadixCompactListRules.table(tab cap) RadixCompactHost.stage_pos(@RadixCompactHost.stage_hit cap)_ _ _ _ P). Qed.
End Wires.
Section File.
Variable cap:nat.
Variables(rs:list RadixRAMTrie.I.entry)(f:library)(x:RadixOperandForest.ast)(w:nat)(m:RadixRAMTrie.trie)(rows:list RadixInternKeys.row)(ids:list(list bool))(syn raw src hd:RadixRAMTrie.trie)(ps:list(list bool)).
Let xs:=map RadixRAMTrie.I.decoded rs.
Let orig:=RadixOrdinaryJobAccess.aliases w x f. Let sites:=RadixOrdinaryJobAccess.positions w x f rows.
Hypotheses(original:xs=emit 0(library_node f)[])(capacity:length rs<2^w)(live:RadixOrdinaryJobAccess.maintains xs w f x m rows ids syn)(indexed:RadixRAMTreeScalar.banks w rs raw src hd ps f).
Context {U:Set}(count pool org slots:term H U).
Local Notation T:=(term H U).
Local Abbreviation put:=(fun t:T=>t).
Local Abbreviation tstore k:=(@RadixRAMTreeLoop.store T k).
Lemma nonshared j z:RadixRAMRequests.map_job number j=RadixRAMCompactItems.job(RadixRAMCompactItems.ordinary z)->RadixRAMRequests.tag j<>RadixRAMRequests.JShared.
Proof. destruct j,z;discriminate. Qed.
Theorem ordinary field pairs j z:RadixRAMCompactItems.safe xs f(RadixRAMCompactItems.ordinary z)->RadixRAMRequests.valid_job w j->RadixRAMRequests.map_job number j=RadixRAMCompactItems.job(RadixRAMCompactItems.ordinary z)->
 RadixCompactAccum.exec stage applied pos(tab cap)word(store raw)(store src)(store hd)(ord syn orig sites)count pool org slots field
 (fun job r=>RadixCompactRowIssued.matches(RadixOperands.file_operands f)field pairs(RadixCompactGuardMeaning.meaning xs f job)r)((200*100)*(w+1)) j(RadixRAMCompactItems.ordinary z).
Proof. intros Safe Size Law t a o;pose proof(@nonshared j z Law)as Good;set(v:=RadixRAMTreeExecution.meaning rs f j);set(q:=suspended t count pool org slots a);set(use:=@native_use U syn orig sites);set(k:=@RadixCompactScalarFrame.more T(var q)(var o)).
 destruct(@RadixCompactOrdinaryActions.scalar cap rs f x w m rows ids syn original capacity live T U put raw src hd ps indexed j z k Safe Size Law)as[n[P Bound]].
 assert(O:RadixBackendWire.path pos(tab cap)(engine raw src hd syn orig sites true(packet j q)o)1 1(graft tree put(RadixRAMTreeExecution.launch raw src hd(tstore syn)(tstore orig)(tstore sites)j k))).
 { pose proof(@RadixCompactScalarFrame.open_ T(tstore raw)(tstore src)(tstore hd)use j(var q)(var o)Good)as Start.
   pose proof(@RadixOrdinaryLift.active _ _ T U tree put RadixRAMTreeLoop.pos pos RadixRAMTreeLoop.table(tab cap)RadixCompactHost.tree_pos(@RadixCompactHost.tree_hit cap)_ _ _ _ Start)as S0;
   unfold use in S0;rewrite rendered,badge in S0;unfold native_use in S0;rewrite RadixCompactScalarFrame.same_launch in S0;exact S0. }
 assert(E:RadixBackendWire.path pos(tab cap)(graft tree put(RadixRAMTreeLoop.out v(tstore raw)(tstore src)(tstore hd)use k))1 1(engine raw src hd syn orig sites v q o)).
 { pose proof(@RadixCompactScalarFrame.close T(tstore raw)(tstore src)(tstore hd)use v(var q)(var o))as Last;
   pose proof(@RadixOrdinaryLift.active _ _ T U tree put RadixRAMTreeLoop.pos pos RadixRAMTreeLoop.table(tab cap)RadixCompactHost.tree_pos(@RadixCompactHost.tree_hit cap)_ _ _ _ Last)as L;
   unfold use in L;rewrite rendered in L;exact L. }
 exists(RadixFileDemands.Guarded v),(1+(1+(n+(1+1))));split;[exact(@RadixCompactGuardMeaning.scalar xs f j(RadixOperands.file_operands f)field pairs Good)|split].
 - eapply RadixBackendWire.link;[apply wake,Good|];eapply RadixBackendWire.link;[exact O|];eapply RadixBackendWire.link;[exact P|];eapply RadixBackendWire.link;[exact E|apply restore].
 - cbn[RadixRAMCompactItems.weight];pose proof(RadixRAMTreeExecution.scalar_cost z);nia. Qed.
End File.
Print Assumptions ordinary.
