From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd Framing ClosedTarget CompactMachine CompactScope CompactRecords RAMLayout RAMPlacement RAMFileLayout RecordRequests RecordDecision RecordContents RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeJobIssue RadixRAMTreeJobMeaning RadixRAMTreeExecution RadixRAMTreeFacts RadixRAMTreeCosts RadixRAMTreeScalar RadixRAMTreeLoop RadixRAMTreeRuns RadixRAMTreeReclaim RadixRAMOperandAccess RadixRAMSource RadixRAMDispatch RadixRAMTrie RadixRAMRequestRows RadixOrdinaryJobAccess RadixOrdinaryJobHost RadixOrdinaryFileGuard RadixOrdinaryPiSteps RadixOrdinaryJob RadixArgumentLayout RadixOperandForest RadixOrdinaryLookup RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** Both injections preserve active interactions.  The equalities on the
    ordinary job and trie labels identify the physical store and the
    return socket used by the queue and the ordinary evaluator. *)
Lemma rename_ext {S T A:Set}(i j:S->T)(t:term S A):(forall x,i x=j x)->rename i t=rename j t.
Proof. intro Eq;induction t using terms;cbn;[reflexivity|rewrite Eq;f_equal;induction H;cbn;congruence]. Qed.
Section Install.
Context {T:Set}(pol:T->bool)(tab:T->T->option(graph@{Set Set Set Set} T nat))(lp:RadixRAMTreeLoop.label->T)(jp:RadixOrdinaryJobHost.label->T).
Hypotheses (lpos:forall s,pol(lp s)=RadixRAMTreeLoop.pos s)(lrule:forall p n g,RadixRAMTreeLoop.table p n=Some g->tab(lp p)(lp n)=Some(place lp g))
 (jpos:forall s,pol(jp s)=RadixOrdinaryJobHost.pos s)(jrule:forall p n g,RadixOrdinaryJobHost.table p n=Some g->tab(jp p)(jp n)=Some(place jp g))
 (wordlab:forall s,lp(RadixRAMTreeRuns.trie s)=jp(RadixOrdinaryJobHost.native_mem s))(office:forall k,lp(RadixRAMTreeLoop.ord k)=jp(RadixOrdinaryJobHost.Ord k)).
Definition bits {U:Set} k:=rename jp(@RadixOrdinaryPiSteps.word U k).
Definition store {U:Set} k:=rename jp(@RadixOrdinaryPiSteps.store U k).
Lemma guard_word {A U:Set}(f:A->term T U)k:sub_term f(rename jp(@RadixOrdinaryPiSteps.word A k))=bits k.
Proof. unfold bits;apply(@RadixOrdinaryLift.ground RadixOrdinaryJobHost.label T A U jp(fun X=>@RadixOrdinaryPiSteps.word X k) f);intros;apply RadixOrdinaryPiSteps.word_g. Qed.
Lemma guard_store {A U:Set}(f:A->term T U)t:sub_term f(rename jp(@RadixOrdinaryPiSteps.store A t))=store t.
Proof. unfold store;apply(@RadixOrdinaryLift.ground RadixOrdinaryJobHost.label T A U jp(fun X=>@RadixOrdinaryPiSteps.store X t) f);intros;apply RadixOrdinaryPiSteps.store_g. Qed.
Lemma plain_word {A U:Set} (f:A->term T U)k:sub_term f(rename lp(@RadixRAMTreeLoop.word A k))=bits k.
Proof. unfold bits,RadixOrdinaryPiSteps.word;rewrite <-RadixRAMTreeRuns.tw,!rename_twice;assert(R:rename(fun x=>lp(RadixRAMTreeRuns.trie x))(@RadixRAMTrie.word A k)=rename(fun x=>jp(RadixOrdinaryJobHost.native_mem x))(@RadixRAMTrie.word A k))by(apply rename_ext,wordlab);rewrite R;pose proof(@guard_word A U f k)as G;unfold bits,RadixOrdinaryPiSteps.word in G;now rewrite !rename_twice in G. Qed.
Lemma plain_store {A U:Set} (f:A->term T U)t:sub_term f(rename lp(@RadixRAMTreeLoop.store A t))=store t.
Proof. unfold store,RadixOrdinaryPiSteps.store;rewrite RadixRAMTreeRuns.loop_store;unfold RadixRAMTreeRuns.mem;rewrite !rename_twice;assert(R0:rename(fun x=>lp(RadixRAMTreeRuns.trie x))(@RadixRAMTrie.store A t)=rename(fun x=>jp(RadixOrdinaryJobHost.native_mem x))(@RadixRAMTrie.store A t))by(apply rename_ext,wordlab);rewrite R0;pose proof(@guard_store A U f t)as G;unfold store,RadixOrdinaryPiSteps.store in G;now rewrite !rename_twice in G. Qed.
Section File.
Variables (rs:list RadixRAMTrie.I.entry)(f:library)(x:RadixOperandForest.ast)(w:nat)(m:RadixRAMTrie.trie)(rows:list RadixInternKeys.row)(ids:list(list bool))(syn raw src hd:RadixRAMTrie.trie)(ps:list(list bool)).
Let xs:=map RadixRAMTrie.I.decoded rs.
Let orig:=RadixOrdinaryJobAccess.aliases w x f. Let posns:=RadixOrdinaryJobAccess.positions w x f rows.
Hypotheses (original:xs=emit 0(library_node f)[])(capacity:length rs<2^w)(live:RadixOrdinaryJobAccess.maintains xs w f x m rows ids syn)
 (checked:RadixRAMTreeScalar.banks w rs raw src hd ps f).
Context {U:Set}(wire:unit->term T U).
Local Abbreviation run:=(fun(g:graph RadixRAMTreeLoop.label unit)n(h:graph RadixRAMTreeLoop.label unit)=>RadixBackendWire.path pol tab(graft lp wire g)n n(graft lp wire h)).
Lemma local g n h:RadixBackendWire.path RadixRAMTreeLoop.pos RadixRAMTreeLoop.table g n n h->run g n h.
Proof. apply(@RadixOrdinaryLift.active _ _ _ _ lp wire RadixRAMTreeLoop.pos pol RadixRAMTreeLoop.table tab lpos lrule). Qed.
Lemma mapped {A:Set}(f0:A->term T U)(g0:unit->term T U)d:sub_term f0(rename lp(@RadixRAMTreeLoop.wire_target A d))=sub_term g0(rename jp(@RadixOrdinaryJobAccess.wire_target unit _ (fun k:list bool=>k)(RadixRAMTreeJobIssue.typed_target d))).
Proof. destruct d;cbn[RadixRAMTreeLoop.wire_target RadixOrdinaryJobAccess.wire_target RadixRAMTreeJobIssue.typed_target rename sub_term map];rewrite !office,!plain_word,!guard_word;reflexivity. Qed.
Lemma borrow p c g d n(o:term RadixRAMTreeLoop.label unit):RadixRAMTreeCosts.source_ok xs f(number p)c->RadixRAMSource.width w g->RadixRAMSource.read_desc(number p)g=source xs(RadixRAMTreeFacts.dtab xs f)(number p)->RadixRAMDispatch.simple(RadixRAMSource.shape g)=false->RadixRAMTreeExecution.target_fields w d->RadixRAMTreeExecution.target_ready xs d n->exists v,run(RadixRAMTreeLoop.invoke(RadixRAMTreeLoop.kind(RadixRAMSource.shape g))(RadixRAMTreeLoop.word(RadixRAMSource.first g))(RadixRAMTreeLoop.word(RadixRAMSource.second g))(RadixRAMTreeLoop.wire_target d)(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns)o)v(RadixRAMTreeExecution.return_(RadixRAMTreeExecution.wants rs f p d)(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns)o) /\v<=(100*100)*S n*(w+1).
Proof. intros Good Wide Law N Fields Ready;destruct(@RadixRAMTreeJobIssue.source rs f x w m rows ids syn original capacity live unit p c g d n(var tt)Good Wide Law N Fields Ready)as[v[P Bound]];set(rest:=sub_term wire(rename lp o)).
 pose proof(@RadixOrdinaryLift.active _ _ unit U jp(fun _:unit=>rest) RadixOrdinaryJobHost.pos pol RadixOrdinaryJobHost.table tab jpos jrule _ _ _ _ P)as Run;exists v;split;[|exact Bound].
 unfold RadixRAMTreeJobIssue.issue,RadixOrdinaryFileGuard.done_,RadixOrdinaryPiSteps.out in Run;cbn[graft place rename sub_graph sub_term map]in Run;rewrite !guard_word,!guard_store in Run.
 unfold RadixRAMTreeLoop.invoke,RadixRAMTreeExecution.return_;cbn[graft place rename sub_graph sub_term map];rewrite !office,!plain_word,!plain_store,(@mapped unit wire(fun _:unit=>rest)d);exact Run. Qed.
Lemma equality p q c t(o:term RadixRAMTreeLoop.label unit):RadixRAMTreeCosts.source_ok xs f(number p)c->placed xs(number q)(CompactRecords.raw_node t)->RadixRAMRequestRows.sized w p->RadixRAMRequestRows.sized w q->exists n,run(RadixRAMTreeLoop.invoke RadixOrdinaryJob.Erased(RadixRAMTreeLoop.word p)(RadixRAMTreeLoop.word[])(node(RadixRAMTreeLoop.ord RadixOrdinaryJob.Raw)[RadixRAMTreeLoop.word q])(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns)o)n(RadixRAMTreeExecution.return_(RadixRAMTreeExecution.eq_value rs f p q)(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns)o) /\n<=(100*100)*(w+1).
Proof. intros Good At Wp Wq;destruct(@RadixRAMTreeJobIssue.equality rs f x w m rows ids syn original capacity live unit p q c t(var tt)Good At Wp Wq)as[v[P Bound]];set(rest:=sub_term wire(rename lp o)).
 pose proof(@RadixOrdinaryLift.active _ _ unit U jp(fun _:unit=>rest) RadixOrdinaryJobHost.pos pol RadixOrdinaryJobHost.table tab jpos jrule _ _ _ _ P)as Run;exists v;split;[|nia];
 unfold RadixRAMTreeJobIssue.issue,RadixOrdinaryFileGuard.done_,RadixOrdinaryPiSteps.out in Run;cbn[graft RadixOrdinaryJobAccess.wire_target place rename sub_graph sub_term map]in Run;rewrite !guard_word,!guard_store in Run.
 unfold RadixRAMTreeLoop.invoke,RadixRAMTreeExecution.return_;cbn[graft place rename sub_graph sub_term map];rewrite !office,!plain_word,!plain_store;exact Run. Qed.
Theorem execute jobs items:Forall(RadixRAMTreeCosts.safe xs f)items->Forall(RadixRAMRequests.valid_job w)jobs->Forall2(RadixRAMTreeFacts.issued xs f)jobs items->forall b(o:term RadixRAMTreeLoop.label unit),exists n,
 run(RadixRAMTreeLoop.loop b(RadixRAMTreeLoop.queue jobs)(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)(RadixRAMTreeLoop.ordinary(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns))o)n(RadixRAMTreeLoop.final(b&&forallb(RadixRAMTreeExecution.meaning rs f)jobs)(RadixRAMTreeLoop.store raw)(RadixRAMTreeLoop.store src)(RadixRAMTreeLoop.store hd)(RadixRAMTreeLoop.ordinary(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns))o) /\n<=((100*100)+3002)*RadixRAMTreeCosts.total items*(w+1)+1.
Proof. apply(@RadixRAMTreeExecution.execute unit run local (fun g n u v z F G=>@RadixBackendWire.link T U pol tab (graft lp wire g) n n(graft lp wire u) F(graft lp wire z)v v G) w rs raw src hd ps f checked(RadixRAMTreeLoop.store syn)(RadixRAMTreeLoop.store orig)(RadixRAMTreeLoop.store posns)(100*100)borrow equality). Qed.
End File.
End Install.
Print Assumptions execute.
