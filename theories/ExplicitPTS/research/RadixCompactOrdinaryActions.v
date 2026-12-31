From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd Framing ClosedTarget CompactMachine CompactScope CompactRecords RAMLayout RAMPlacement RAMFileLayout RecordRequests RecordDecision RecordContents RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixCompactOrdinary RadixCompactHostWords RadixCompactHost RadixRAMCompactScalarMeasured RadixRAMCompactScalarRun RadixRAMTreeJobIssue RadixRAMTreeJobMeaning RadixRAMTreeExecution RadixRAMTreeFacts RadixRAMTreeCosts RadixRAMTreeScalar RadixRAMTreeLoop RadixRAMTreeRuns RadixRAMTreeReclaim RadixRAMOperandAccess RadixRAMSource RadixRAMDispatch RadixRAMTrie RadixRAMRequestRows RadixOrdinaryJobAccess RadixOrdinaryJobHost RadixOrdinaryFileGuard RadixOrdinaryPiSteps RadixOrdinaryJob RadixArgumentLayout RadixOperandForest RadixOrdinaryLookup RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Notation H:=RadixCompactHost.label.
Local Notation tree:=RadixCompactHost.tree.
Local Notation worker:=RadixCompactHostWords.job.
Local Notation word:=RadixCompactHostWords.word.
Local Notation store:=RadixCompactHostWords.store.
Local Notation pos:=RadixCompactHost.pos.
Local Notation tab:=RadixCompactHost.table.
Lemma tree_w {A U:Set}(v:A->term H U)k:sub_term v(rename tree(@RadixRAMTreeLoop.word A k))=word k.
Proof. rewrite RadixCompactHostWords.tree_word;apply RadixRAMCompactScalarRun.literal_word. Qed.
Lemma tree_s {A U:Set}(v:A->term H U)k:sub_term v(rename tree(@RadixRAMTreeLoop.store A k))=store k.
Proof. rewrite RadixCompactHostWords.tree_store;apply RadixRAMCompactScalarRun.literal_store. Qed.
Lemma job_w {A U:Set}(v:A->term H U)k:sub_term v(rename worker(@RadixOrdinaryPiSteps.word A k))=word k.
Proof. rewrite RadixCompactHostWords.job_word;apply RadixRAMCompactScalarRun.literal_word. Qed.
Lemma job_s {A U:Set}(v:A->term H U)k:sub_term v(rename worker(@RadixOrdinaryPiSteps.store A k))=store k.
Proof. rewrite RadixCompactHostWords.job_store;apply RadixRAMCompactScalarRun.literal_store. Qed.
Section File.
Variable cap:nat.
Variables (rs:list RadixRAMTrie.I.entry)(f:library)(x:RadixOperandForest.ast)(w:nat)(m:RadixRAMTrie.trie)(rows:list RadixInternKeys.row)(ids:list(list bool))(syn:RadixRAMTrie.trie).
Let xs:=map RadixRAMTrie.I.decoded rs.
Let orig:=RadixOrdinaryJobAccess.aliases w x f. Let posns:=RadixOrdinaryJobAccess.positions w x f rows.
Hypotheses(original:xs=emit 0(library_node f)[])(capacity:length rs<2^w)(live:RadixOrdinaryJobAccess.maintains xs w f x m rows ids syn).
Context {A U:Set}(wire:A->term H U).
Local Abbreviation run:=(fun(g:graph RadixRAMTreeLoop.label A)n(h:graph RadixRAMTreeLoop.label A)=>RadixBackendWire.path pos(tab cap)(graft tree wire g)n n(graft tree wire h)).
Lemma installed y z rhs:RadixOrdinaryJobHost.table y z=Some rhs->tab cap(worker y)(worker z)=Some(place worker rhs).
Proof. intro F;now rewrite RadixCompactHostWords.job_rules,F. Qed.
Lemma local g n z:RadixBackendWire.path RadixRAMTreeLoop.pos RadixRAMTreeLoop.table g n n z->run g n z.
Proof. apply(@RadixOrdinaryLift.active _ _ A U tree wire RadixRAMTreeLoop.pos pos RadixRAMTreeLoop.table(tab cap) RadixCompactHost.tree_pos(@RadixCompactHost.tree_hit cap)). Qed.
Lemma borrow p c g d n(o:term RadixRAMTreeLoop.label A):RadixRAMCompactItems.source_ok xs f(number p)c->RadixRAMSource.width w g->RadixRAMSource.read_desc(number p)g=source xs(RadixRAMTreeFacts.dtab xs f)(number p)->RadixRAMDispatch.simple(RadixRAMSource.shape g)=false->RadixRAMTreeExecution.target_fields w d->RadixRAMTreeExecution.target_ready xs d n->exists v,run(RadixRAMTreeLoop.invoke(RadixRAMTreeLoop.kind(RadixRAMSource.shape g))(RadixRAMTreeLoop.word(RadixRAMSource.first g))(RadixRAMTreeLoop.word(RadixRAMSource.second g))(RadixRAMTreeLoop.wire_target d)(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns)o)v(RadixRAMTreeExecution.return_(RadixRAMTreeExecution.wants rs f p d)(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns)o) /\v<=(100*100)*S n*(w+1) /\
 (forall t,d=RadixRAMDispatch.single t->RadixRAMSource.shape g<>RadixRAMSource.Applied->closed 0(ordinary(contents_at xs)(number t))->v<=(12*100)*(w+1)).
Proof. intros Good Wide Law N Fields Ready;destruct(@RadixCompactOrdinary.source rs f x w m rows ids syn original capacity live unit p c g d n(var tt)Good Wide Law N Fields Ready)as[v[P[Bound Shared]]];set(rest:=sub_term wire(rename tree o)).
 pose proof(@RadixOrdinaryLift.active _ _ unit U worker(fun _:unit=>rest) RadixOrdinaryJobHost.pos pos RadixOrdinaryJobHost.table(tab cap) RadixCompactHostWords.job_pos installed _ _ _ _ P)as Run;exists v;split;[|auto].
 destruct d;unfold RadixRAMTreeJobIssue.issue,RadixOrdinaryFileGuard.done_,RadixOrdinaryPiSteps.out in Run;cbn[graft RadixRAMTreeJobIssue.typed_target RadixOrdinaryJobAccess.wire_target place rename sub_graph sub_term map]in Run;rewrite !job_w,!job_s in Run;
 unfold RadixRAMTreeLoop.invoke,RadixRAMTreeExecution.return_;cbn[graft RadixRAMTreeLoop.wire_target place rename sub_graph sub_term map];rewrite !RadixCompactHostWords.listen,!tree_w,!tree_s;exact Run. Qed.
Lemma equality p q c t(o:term RadixRAMTreeLoop.label A):RadixRAMCompactItems.source_ok xs f(number p)c->placed xs(number q)(CompactRecords.raw_node t)->RadixRAMRequestRows.sized w p->RadixRAMRequestRows.sized w q->exists n,run(RadixRAMTreeLoop.invoke RadixOrdinaryJob.Erased(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word[])(node(RadixRAMTreeLoop.ord RadixOrdinaryJob.Raw)[RadixRAMTreeLoop.word q])(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns)o)n(RadixRAMTreeExecution.return_(RadixRAMTreeExecution.eq_value rs f p q)(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns)o) /\n<=(100*100)*(w+1).
Proof. intros Good At Wp Wq;destruct(@RadixCompactOrdinary.equality rs f x w m rows ids syn original capacity live unit p q c t(var tt)Good At Wp Wq)as[v[P Bound]];set(rest:=sub_term wire(rename tree o)).
 pose proof(@RadixOrdinaryLift.active _ _ unit U worker(fun _:unit=>rest) RadixOrdinaryJobHost.pos pos RadixOrdinaryJobHost.table(tab cap) RadixCompactHostWords.job_pos installed _ _ _ _ P)as Run;exists v;split;[|nia];
 unfold RadixRAMTreeJobIssue.issue,RadixOrdinaryFileGuard.done_,RadixOrdinaryPiSteps.out in Run;cbn[graft RadixOrdinaryJobAccess.wire_target place rename sub_graph sub_term map]in Run;rewrite !job_w,!job_s in Run.
 unfold RadixRAMTreeLoop.invoke,RadixRAMTreeExecution.return_;cbn[graft place rename sub_graph sub_term map];rewrite !RadixCompactHostWords.listen,!tree_w,!tree_s;exact Run. Qed.
Variables (raw src hd:RadixRAMTrie.trie)(ps:list(list bool)).
Hypothesis indexed:RadixRAMTreeScalar.banks w rs raw src hd ps f.
Lemma scalar j z(o:term RadixRAMTreeLoop.label A):RadixRAMCompactItems.safe xs f(RadixRAMCompactItems.ordinary z)->RadixRAMRequests.valid_job w j->RadixRAMRequests.map_job number j=RadixRAMCompactItems.job(RadixRAMCompactItems.ordinary z)->exists n,
 run(RadixRAMTreeExecution.launch raw src hd(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns) j o)n(RadixRAMTreeLoop.out(RadixRAMTreeExecution.meaning rs f j)(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)(RadixRAMTreeLoop.ordinary(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns))o) /\n<=(100*100+3000)*RadixRAMTreeCosts.weight z*(w+1).
Proof. intros Safe Size Law. refine(@RadixRAMCompactScalarMeasured.scalar A run local (fun g n u v z F G=>@RadixBackendWire.link H U pos(tab cap)(graft tree wire g)n n(graft tree wire u)F(graft tree wire z)v v G) w rs raw src hd ps f indexed(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns)(100*100) _ equality j z o Safe Size Law).
 intros p c g d n out P W Desc Non Fields Ready;destruct(@borrow p c g d n out P W Desc Non Fields Ready)as[v[T[K _]]];exists v;auto. Qed.
End File.
Print Assumptions borrow.
Print Assumptions equality.
Print Assumptions scalar.
