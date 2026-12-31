From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector ClosedTarget CompactMachine CompactScope CompactRecords RAMLayout RAMPlacement RAMFileLayout RAMDeclarations FileBindings RecordRequests RecordContents RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixCompactClassify RadixCompactBetaMeaning RadixCompactGuardMeaning RadixCompactAccum RadixCompactApplied RadixCompactHostWords RadixCompactSharedRead RadixCompactListRules RadixPoolHeadSteps RadixJointBounds RadixPositionTable RadixRAMCompactItems RadixCompactPoolSites RadixRAMTreeFacts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Notation H:=RadixCompactHost.label. Local Notation stage:=RadixCompactHost.stage. Local Notation word:=RadixCompactHostWords.word. Local Notation store:=RadixCompactHostWords.store.
Local Notation pos:=RadixCompactHost.pos. Local Notation tab:=RadixCompactHost.table.
Section Job.
Variable cap:nat.
Context {U:Set}.
Variables(w:nat)(rs:list RadixRAMTrie.I.entry)(raw src hd:RadixRAMTrie.trie)(lib:library).
Variables(interner:RadixRAMTrie.trie)(rows:list RadixInternKeys.row)(ids:list(list bool)).
Let xs:=map RadixBackendIndexed.decoded rs. Let k:=S(S(S w)). Let f:=S(S k). Let ts:=RadixJointBounds.forest lib.
Let pool:=@store U(RadixPoolDirectory.store_for k lib). Let org:=@store U(RadixPositionTable.origin_db k lib). Let slots:=@store U(RadixPositionTable.position_db f rows ts).
Variables(ord:term H U)(count:list bool)(acc tail o:term H U).
Hypotheses (original:xs=emit 0(library_node lib)[])(scoped:scoped_file lib=true)(space:2*RadixArgumentLayout.lib_size lib<=2^k)(legal:RadixArgumentLayout.legal_file lib)(valid:RadixInternKeys.valid f interner rows)
 (classes:Forall2(RadixInternKeys.has rows)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ids).
Local Notation classify:=(RadixCompactSharedRead.classify ord pool org slots count acc tail o).
Local Notation step:=(RadixCompactSharedRead.run raw src hd ord pool org slots count o).
Theorem emit_row c owner id p a b dest:RadixRAMCompactItems.source_ok xs lib(number p)c->
 source xs(RadixRAMTreeFacts.dtab xs lib)(number p)=applied(raw_at(number a))(erased_at(number b))->
 is_pi xs(statement_pos(RadixRAMTreeFacts.dtab xs lib)(number id))=true->number dest=child xs(statement_pos(RadixRAMTreeFacts.dtab xs lib)(number id))0->
 In(false,number dest)(RadixPoolSites.file_at lib 0)->length p=w->length a=w->length b=w->length dest=w->exists r n,
 RadixCompactRowIssued.matches(RadixOperands.file_operands lib)f rows(RadixCompactGuardMeaning.meaning xs lib(RadixRAMRequests.shared owner id p))r /\
 RadixBackendWire.path pos(tab cap)(equation(RadixCompactClassify.field raw src hd RadixRAMSource.Applied p a b dest)classify)n n
 (step tail(RadixCompactAccum.emit stage(fun cl=>RadixCompactHost.row(RadixPoolEmit.Applied cl))word f r acc)) /\n<=7*w+9*k+23*f+57.
Proof. intros(g&G&env&L&Lim&Glob&Place&Scope&_) Src Pi Dest Site Pw Aw Bw Dw;
 destruct(@RadixCompactBetaMeaning.exact_fields xs lib(number id)(number p)c g(length env)(number a)(number b)(number dest)original scoped legal Lim Place Scope Src Site)as[i[j[code[Body[Target[Arg Agrees]]]]]];
 assert(Bounds:forall v,length v=w->number v<2^w)by(intros v <-;apply NetALU.word_range).
 destruct(@RadixCompactApplied.application H stage RadixCompactHost.domain RadixCompactHost.pad pos(tab cap) RadixCompactHost.stage_pos RadixCompactHost.domain_pos RadixCompactHost.pad_pos(@RadixCompactHost.stage_hit cap)(@RadixCompactHost.domain_rules cap)(@RadixCompactHost.pad_rules cap) eq_refl eq_refl eq_refl eq_refl(fun v=>eq_refl) U(store raw)(store src)(store hd)ord(word count)acc tail o w lib interner rows ids(number a)(number dest)(number b)i j code p scoped space valid classes Body Target Arg(Bounds a Aw)(Bounds dest Dw)(Bounds b Bw)Pw)as[u[n[Found[P[Flags Cost]]]]];
 set(e:=RadixPositionTable.at_pos f rows(AdaptiveMarker.embed(RecordRequests.erase code),u))in *;set(r:=RadixFileDemands.Applied i j(RadixPositionTable.name e)(RadixPositionTable.closed0 e));exists r,n;split.
 - unfold RadixCompactGuardMeaning.meaning,RadixCompactGuardMeaning.field;cbn [RadixRAMRequests.map_job RadixRAMRequests.interpret];unfold RadixRAMTreeFacts.dtab in Pi,Dest;rewrite RadixPoolHeadFacts.count_eq in Pi,Dest;rewrite Pi,<-Dest;exact(Agrees f rows u Flags).
 - split;[|exact Cost];unfold RadixCompactApplied.start,RadixCompactApplied.end_,RadixCompactApplied.cons,RadixCompactApplied.store,RadixCompactApplied.word in P;rewrite !RadixCompactHostWords.pad_word,!RadixCompactHostWords.pad_store in P;rewrite <-(RadixPoolHeadSteps.canon _ Aw),<-(RadixPoolHeadSteps.canon _ Bw),<-(RadixPoolHeadSteps.canon _ Dw)in P;exact P. Qed.
End Job.
Print Assumptions emit_row.
