From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation Lia.
From PTSrk.ExplicitPTS Require Import NetAdd CompactMachine CompactScope CompactRecords RAMLayout RAMPlacement RecordRequests RecordContents ParallelJudgments RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixCompactSharedJob RadixCompactOrdinaryExec RadixCompactAssets RadixCompactFileRows RadixCompactStream RadixCompactAccum RadixRAMCompactMeasured RadixCompactHostWords.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Notation H:=RadixCompactHost.label. Local Notation stage:=RadixCompactHost.stage. Local Notation word:=RadixCompactHostWords.word. Local Notation store:=RadixCompactHostWords.store.
Local Notation pos:=RadixCompactHost.pos. Local Notation tab:=RadixCompactHost.table.
(** [RadixRAMCompactMeasured.compact_bank] supplies the typed queue and its
    per-request weights. The accumulator emits answers in reverse postorder.
    [execute] relates each emitted row to its original file request, including
    repeated requests, and accounts for the complete traversal. *)
Section File.
Variable cap:nat.
Variables(rs:list RadixRAMTrie.I.entry)(lib:library)(x:RadixOperandForest.ast)(w:nat)(m:RadixRAMTrie.trie)(rows:list RadixInternKeys.row)(ids:list(list bool))(syn raw src hd:RadixRAMTrie.trie)(ps:list(list bool)).
Variables(jm:RadixRAMTrie.trie)(rr:list RadixInternKeys.row)(ii:list(list bool))(cword:list bool).
Let xs:=map RadixBackendIndexed.decoded rs. Let k:=S(S(S w)). Let f:=S(S k). Let ts:=RadixJointBounds.forest lib.
Hypotheses(original:xs=emit 0(library_node lib)[])(scoped:scoped_file lib=true)(live:RadixOrdinaryJobAccess.maintains xs w lib x m rows ids syn)(indexed:RadixRAMTreeScalar.banks w rs raw src hd ps lib)
 (space:2*RadixArgumentLayout.lib_size lib<=2^k)(valid:RadixInternKeys.valid f jm rr)(names:Forall2(RadixInternKeys.has rr)(map(fun z=>RadixInternKeys.encode f(fst z))(RadixSpanBank.sites 0 ts))ii)(width:length cword=w)(count:number cword=CompactScope.entries lib).
Context {U:Set}.
Let pool:=@store U(RadixPoolDirectory.store_for k lib). Let org:=@store U(RadixPositionTable.origin_db k lib). Let slots:=@store U(RadixPositionTable.position_db f rr ts).
Let ord:=node(RadixCompactHost.tree(RadixRAMTreeLoop.New RadixRAMTreeLoop.Ordinary))[store syn;store(RadixOrdinaryJobAccess.aliases w x lib);store(RadixOrdinaryJobAccess.positions w x lib rows)]:term H U.
Let issued j r:=RadixCompactRowIssued.matches(RadixOperands.file_operands lib)f rr(RadixCompactGuardMeaning.meaning xs lib j)r.
Let applied b:=RadixCompactHost.row(RadixPoolEmit.Applied b).
Let rate:=(200*100)*(w+1).
Let one:=RadixCompactAccum.exec stage applied pos(tab cap)word(store raw)(store src)(store hd)ord(word cword)pool org slots f issued rate.
Lemma jobs js zs:Forall2(fun j s=>RadixRAMRequests.map_job number j=RadixRAMCompactItems.job s)js zs->Forall(RadixRAMRequests.valid_job w)js->Forall(RadixRAMCompactItems.safe xs lib)zs->Forall2 one js zs.
Proof. induction 1 as[|j z js zs Law Rest IH];intros Sizes Safe;[constructor|];inversion Sizes as[|? ? V Vs];inversion Safe as[|? ? G Gs];constructor;[|now apply IH];destruct z as[wt|site id p c].
 - exact(@RadixCompactOrdinaryExec.ordinary cap rs lib x w m rows ids syn raw src hd ps original(RadixRAMTreeScalar.capacity indexed)live indexed U(word cword)pool org slots f rr j wt G V Law).
 - destruct j;cbn [RadixRAMRequests.map_job RadixRAMCompactItems.job]in Law;try discriminate;injection Law as <- <- <-;eapply(@RadixCompactSharedJob.execute cap rs lib x w m rows ids syn raw src hd ps jm rr ii cword original scoped live indexed space valid names width count U);assumption. Qed.
Variables(bank env h marks extra:term H U).
Definition begin js o:=RadixCompactAccum.enter stage word(store raw)(store src)(store hd)ord(word cword)pool org slots bank env h marks extra js RadixCompactAssets.nil_ o.
Definition emitted out o:=RadixCompactAccum.exited stage(store raw)(store src)(store hd)ord(word cword)pool org slots bank env h marks extra(RadixCompactStream.output f out)o.
Theorem execute js q:let zs:=RadixRAMCompactItems.file_items xs 0 lib in
 Forall2(fun j s=>RadixRAMRequests.map_job number j=RadixRAMCompactItems.job s)js zs->Forall(RadixRAMRequests.valid_job w)js->Forall(RadixRAMCompactItems.safe xs lib)zs->RadixRAMCompactItems.total zs<=10*q->forall o,exists out d,
 RadixBackendWire.path pos(tab cap)(begin js o)d d(emitted out o)/\Permutation(rev(RadixCompactRowOrder.file_post lib))(requests lib) /\Forall2(RadixFileDemands.issued(RadixOperands.file_operands lib)f rr)(rev(RadixCompactRowOrder.file_post lib))out /\d<=(200*100)*10*q*(w+1)+4.
Proof. intros zs Law Size Safe Bound o;pose proof(@jobs js zs Law Size Safe)as J;
 destruct(@RadixCompactAccum.collected H stage (RadixCompactHost.row RadixPoolEmit.Nil) applied pos(tab cap)RadixCompactHost.stage_pos(@RadixCompactHost.stage_hit cap)U word(store raw)(store src)(store hd)ord(word cword)pool org slots bank env h marks extra f issued rate js zs o J)as[us[d[Rel[Path B]]]];
 destruct(@RadixCompactFileRows.measured_rows xs lib js f rr us(RadixRAMTreeScalar.framed indexed)original scoped Law Rel)as[Perm Valid];exists(rev us),d;split;[exact Path|split;[exact Perm|split;[exact Valid|unfold rate in B;nia]]]. Qed.
End File.
Print Assumptions execute.
