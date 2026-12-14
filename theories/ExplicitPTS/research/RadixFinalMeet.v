From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require RadixFinalPorts RadixStoreErase RadixResolveRun RadixVerdictAdapter RadixExecuteSeed RadixVerdictFeed.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Connect.
Variable b:nat.
Local Abbreviation T:=(RadixFinalPorts.label b).
Local Abbreviation p:=(@RadixFinalPorts.pos b).
Local Abbreviation a:=(@RadixFinalPorts.aux b).
Local Abbreviation t:=(@RadixFinalPorts.table b).
Local Abbreviation gc:=(@RadixFinalPorts.GC b).
Local Abbreviation c:=(@RadixFinalPorts.c b _).
Local Abbreviation j:=(@RadixFinalPorts.source b).
Local Abbreviation i:=(@RadixFinalPorts.master b).
Local Abbreviation k:=(@RadixFinalPorts.native b).
Local Abbreviation r:=(@RadixFinalPorts.resolve b).
Local Abbreviation wire:=(@RadixFinalPorts.wire b).
Local Abbreviation seed:=(@RadixFinalPorts.seed b).
Local Abbreviation own:=(RadixPositiveErase.owned p a 4).
Local Abbreviation line:=(RadixScatterNextLinearTrace.line p t).
Definition fields {A:Set} f:=rename j(@RadixMasterHeader.blank b A f).
Definition program {A:Set} q os:=let coord:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits(S b)q in
 rename i(@RadixScatterNextFinish.native_program(RadixLevelGather.aw coord)rw A(RadixScatterNextFinish.batch_list os coord)).
Definition tokens q lib m rs rr bank:=let w:=NetBits.width(S b)q in rename j(RadixMasterSocket.operand_stream b(S(S(S w)))lib m rs rr bank).
Definition resume {A:Set}(prog tok fg rw residual out:term T A):=c RadixFinalPorts.Resume[prog;tok;fg;rw;residual;c RadixFinalPorts.Result[out]].
Definition built {A:Set} f xs l rt marker(next:term T A):=equation(node(r(RadixResolvePorts.C RadixResolvePorts.Built))[rename r(RadixResolveRun.roots f xs);rename r(RadixResolveWords.memory l);rename r(RadixResolveWords.memory rt);rename r(RadixResolveWords.word RadixResolvePorts.Mem marker);rename r(RadixResolveWords.num RadixResolvePorts.Mem f 0)])next.
Definition pack {A:Set} f l rt marker(residual:term T A):=let word:=fun bs=>rename r(RadixResolveWords.word RadixResolvePorts.Mem bs)in
 c RadixFinalPorts.Pair[rename r(RadixResolveWords.memory l);c RadixFinalPorts.Pair[rename r(RadixResolveWords.memory rt);c RadixFinalPorts.Pair[word marker;c RadixFinalPorts.Pair[word(digits f 0);residual]]]].
Lemma word_identity {A:Set} bs:rename r(@RadixResolveWords.word A RadixResolvePorts.Mem bs)=rename wire(RadixVerdictWire.raw bs).
Proof. induction bs as[|z bs IHbs];[reflexivity|lazymatch goal with |- _ = ?rhs=>change(node(wire(RadixVerdictWire.D(RadixVerdictWire.RawBit z)))[rename r(RadixResolveWords.word RadixResolvePorts.Mem bs)]=rhs)end;rewrite IHbs;reflexivity]. Qed.
Lemma rooted {A:Set} f x:rename r(@RadixResolveRun.root A f x)=rename wire(RadixVerdictWire.root f x).
Proof. destruct x as[n|v n].
 - change(@node T A(wire(RadixVerdictWire.D RadixVerdictWire.Guard))[rename r(RadixResolveWords.word RadixResolvePorts.Mem(digits f n))]=@node T A(wire(RadixVerdictWire.D RadixVerdictWire.Guard))[rename wire(RadixVerdictWire.raw(digits f n))]);now rewrite word_identity.
 - change(@node T A(wire(RadixVerdictWire.D RadixVerdictWire.Window))[rename r(RadixResolveWords.word RadixResolvePorts.Mem(digits f v));rename r(RadixResolveWords.word RadixResolvePorts.Mem(digits f n))]=@node T A(wire(RadixVerdictWire.D RadixVerdictWire.Window))[rename wire(RadixVerdictWire.raw(digits f v));rename wire(RadixVerdictWire.raw(digits f n))]);now rewrite !word_identity. Qed.
Lemma listed {A:Set} f xs:rename r(@RadixResolveRun.roots A f xs)=rename wire(RadixVerdictWire.roots f xs).
Proof. induction xs as[|[u v]xs IH];[reflexivity|cbn [RadixResolveRun.roots RadixResolvePorts.out RadixVerdictWire.roots RadixVerdictWire.d rename map];rewrite !rooted,IH;reflexivity]. Qed.
Lemma mem_word {A:Set} bs:own(rename r(@RadixResolveWords.word A RadixResolvePorts.Mem bs))=true.
Proof. induction bs;[apply RadixStoreErase.leaf;reflexivity|apply RadixStoreErase.one;[reflexivity|reflexivity|assumption]]. Qed.
Lemma mem_store {A:Set} l:own(rename r(@RadixResolveWords.memory A l))=true.
Proof. unfold RadixResolveWords.memory,RadixChoiceQuery.store,RadixChoiceWords.store;rewrite !rename_twice;
 eapply (@RadixStoreErase.lift _ _ _ _ RadixRAMTrie.pos _ RadixRAMTrie.aux);[intros;reflexivity|intros;reflexivity|apply RadixStoreErase.trie]. Qed.
Lemma owned_pack {A:Set} f l rt marker(u:term T A):own u=true->own(pack f l rt marker u)=true.
Proof. intro H;unfold pack;repeat first[assumption|apply mem_store|apply mem_word|apply RadixStoreErase.two;[reflexivity|reflexivity| |]]. Qed.
Definition mass {A:Set} f l rt marker(u:term T A):=agents(pack f l rt marker u).
Lemma masses {A:Set} f l rt marker(u:term T A):mass f l rt marker u=
 6+agents(@RadixRAMTrie.store A l)+agents(@RadixRAMTrie.store A rt)+length marker+f+agents u.
Proof. assert(W:forall bs,agents(@RadixResolveWords.word A RadixResolvePorts.Mem bs)=S(length bs))by(intro bs;induction bs;cbn [RadixResolveWords.word agents map fold_right length];lia).
 unfold mass,pack,RadixResolveWords.memory,RadixChoiceQuery.store,RadixChoiceWords.store;cbn [RadixFinalPorts.c agents map fold_right];rewrite !PRAMPortSignature.count_ports,!W,digits_length;lia. Qed.
Lemma drain {A:Set} f xs l rt marker(prog tok fg rw residual out:term T A):own residual=true->
 exists d,line(built f xs l rt marker(resume prog tok fg rw residual out))d
 (@RadixFinalPorts.start b _(rename wire(RadixVerdictWire.roots f xs))fg rw prog tok out) /\ d=3+2*mass f l rt marker residual.
Proof. intro Owned;set(clean:=c RadixFinalPorts.Clean[rename r(RadixResolveRun.roots f xs);prog;tok;fg;rw;out]).
 pose proof(@owned_pack A f l rt marker residual Owned)as Good.
 assert(Gather:forall s,p s=true->a s<=4->t s(gc RadixPositiveErase.Erase)=Some(RadixPositiveErase.template gc(a s))).
 { intros s P V;cbn[RadixFinalPorts.table];rewrite P,(proj2(Nat.leb_le _ _)V);reflexivity. }
 destruct(@RadixPositiveErase.retire T gc p a t 4(fun _=>eq_refl)Gather eq_refl A [pack f l rt marker residual]clean ltac:(cbn[forallb];now rewrite Good))as[d[P D]].
 exists(1+(1+(d+1)));split.
 - eapply RadixScatterNextLinearTrace.join with(n:=1);[apply RadixScatterNextLinearTrace.once;reflexivity|].
   eapply RadixScatterNextLinearTrace.join with(n:=1);[apply RadixScatterNextLinearTrace.once;reflexivity|].
   eapply RadixScatterNextLinearTrace.join;[exact P|];rewrite <-listed;apply RadixScatterNextLinearTrace.once;reflexivity.
 - cbn [map fold_right]in D;unfold mass;lia. Qed.
Lemma gauge {A:Set}f:rename wire(@RadixVerdictWire.field A f)=fields f.
Proof. induction f;[reflexivity|lazymatch goal with |- _ = ?rhs=>change(node(wire(RadixVerdictWire.D RadixVerdictWire.GaugeBit))[rename wire(RadixVerdictWire.field f)]=rhs)end;rewrite IHf;reflexivity]. Qed.
Lemma prep {A:Set} q xs(prog tok:term T A)(out:term RadixLevelHost.symbol A):let w:=NetBits.width(S b)q in let f:=RadixScatterNextInputs.field_for_words q in let rw:=RadixCatalogCost.field_bits(S b)q in
 0<length xs<=RadixCatalogRun.size_bound q->Forall(RadixVerdictRows.ok(w+5))xs->
 exists pr d,RadixPartition.seq_of pr=map RadixVerdictJoin.pair_roots xs /\RadixPartition.leaves pr=length xs /\RadixPartition.height pr<=RadixVerdictJoin.hwidth(length xs) /\
 line(@RadixFinalPorts.start b _(rename wire(RadixVerdictWire.roots(w+5)xs))(fields f)(fields rw)prog tok(rename k out))d
 (@RadixFinalPorts.begin_ b _(fields f)(fields rw)prog tok(rename k(RadixCatalogVerdict.verdict_ports(S b)q pr out))) /\ d<=2001*(q+1)*(w+5).
Proof. intros w f rw N O;destruct(@RadixVerdictAdapter.prepared T wire k p t (@RadixVerdictExecute.wire_pol b)(@RadixFinalPorts.wire_hit b)
 ltac:(intros a0 s E;exact(f_equal (@RadixFinalPorts.verdict b)(@RadixVerdictFeed.tags b a0 s E))) A(S b)q xs out(c RadixFinalPorts.Launch[prog;tok])ltac:(lia)N O)as[pr[d[Seq[L[H[P Bound]]]]]].
 unfold RadixVerdictAdapter.socket,RadixVerdictAdapter.delivered in P;rewrite !gauge in P;exists pr,(d+1);split;[exact Seq|split;[exact L|split;[exact H|split]]].
 - eapply RadixScatterNextLinearTrace.join;[exact P|apply RadixScatterNextLinearTrace.once;reflexivity].
 - nia. Qed.
End Connect.
Print Assumptions drain.
Print Assumptions prep.
