From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetBits.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOccurrenceGroups RadixLevelGather SparseViewNames
 RadixCatalogCost RadixCatalog RadixGatherNames RadixCatalogRun RadixCatalogPacking.
From PTSrk.ExplicitPTS.research Require RadixGatherDirectory RadixGatherDirectoryBatch RadixGatherPairPorts RadixCatalogLoad
 RadixStoredLevel RadixScatterNextInputs RadixPaddedGather RadixScatterPair.
Import ListNotations.
Set Implicit Arguments.
Local Abbreviation desc:=RadixGatherDirectory.descriptor.
Local Abbreviation parents:=RadixScatterNextInputs.parents.
Local Abbreviation home:=RadixScatterNextInputs.home_width.
Local Abbreviation coord:=RadixScatterNextInputs.field_for_words.
Definition addresses c data_ vs w s:=RadixGatherDirectory.Descriptor(bits c s)
 (bits c(resolve data_ vs w(child w s false)))(bits c(resolve data_ vs w(child w s true))).
Definition declared ts j c:=map(addresses c(catalog_bank ts)(padded_atlas ts)(2^j))(parents ts j).
Definition tree ts j c:=match pack_rows(home ts j)(declared ts j c) with
 |Some t=>t|None=>Leaf(RadixGatherDirectory.Descriptor [] [] []) end.
Definition layer ts j c:=RadixCatalogLoad.Layer(home ts j)(tree ts j c).
Lemma descriptor_bank ts j c:
 let h:=home ts j in let t:=tree ts j c in
 seq_of t=declared ts j c /\ Some t=pack_rows h(seq_of t) /\ height t<=h /\
 length(seq_of t)=length(parents ts j).
Proof.
 intros h t. assert(C:length(declared ts j c)<=2^h)by(unfold declared;rewrite length_map;apply(RadixScatterNextInputs.directories ts j c)).
 pose proof(@pack_rows_contents _ h (declared ts j c) C)as E;pose proof(@pack_rows_height _ h (declared ts j c))as H.
 unfold t,tree;fold h;destruct(pack_rows h(declared ts j c))as [u|]eqn:R.
 - cbn [opt_contents] in E;cbn [opt_height] in H;rewrite E;split;[reflexivity|split;[now symmetry|split;[exact H|unfold declared;apply length_map]]].
 - assert(L:length(declared ts j c)>0)by(unfold declared,parents,sites;rewrite length_map;cbn;lia).
   apply(f_equal (@length desc))in E;cbn [opt_contents length] in E;lia.
Qed.
Lemma requests c h data_ vs w ps:forall i,
 map(RadixGatherDirectoryBatch.req h)(combine(map(addresses c data_ vs w) ps)(seq i(length ps)))=
 slots c(S h)data_ vs w (2*i)ps.
Proof.
 induction ps as [|s ps IH];intro i;[reflexivity|].
 cbn [slots seq length map combine RadixGatherDirectoryBatch.req addresses RadixGatherDirectory.left_addr
 RadixGatherDirectory.right_addr RadixGatherDirectory.parent].
 unfold RadixLevelGather.query;rewrite (proj1(RadixScatterPair.double_keys h i)),(proj2(RadixScatterPair.double_keys h i)).
 f_equal;replace (S(S(2*i)))with(2*S i)by lia;apply IH.
Qed.
Lemma qrows c h data_ vs w ps:forall i,
 flat_map(RadixGatherDirectoryBatch.qrows h)(combine(map(addresses c data_ vs w)ps)(seq i(length ps)))=
 RadixScatterNextInputs.numbered_queries c(S h)(2*i)(destinations data_ vs w ps).
Proof.
 induction ps as [|s ps IH];intro i;[reflexivity|].
 cbn [seq length map flat_map combine RadixGatherDirectoryBatch.qrows addresses RadixGatherDirectory.left_addr
 RadixGatherDirectory.right_addr RadixGatherDirectory.parent destinations RadixScatterNextInputs.numbered_queries List.app].
 rewrite (proj1(RadixScatterPair.double_keys h i)),(proj2(RadixScatterPair.double_keys h i));f_equal;f_equal.
 replace(S(S(2*i)))with(2*S i)by lia;apply IH.
Qed.
Lemma descriptor_good b q ts j:0<b->operands_size ts<=q->RadixCatalogLoad.valid(aw(coord q))(field_bits b q)(layer ts j(coord q)).
Proof.
 intros B M;destruct(descriptor_bank ts j (coord q))as [E [P [H L]]].
 destruct(RadixScatterNextInputs.directories ts j(coord q))as [Bound [Cap _]].
 unfold RadixCatalogLoad.valid,layer;cbn [RadixCatalogLoad.descriptors RadixCatalogLoad.h];split;[exact P|].
 rewrite L;split;[exact Cap|split].
 - eapply Nat.le_trans;[exact Bound|];eapply Nat.le_trans;[|apply field_capacity;exact B];lia.
 - rewrite E;unfold declared;rewrite Forall_map;apply Forall_forall;intros s _;repeat split;apply bits_length.
Qed.
Theorem instruction_agrees ts j c:
 RadixCatalogLoad.batch_of(layer ts j c)=RadixStoredLevel.batch ts j c.
Proof.
 destruct(descriptor_bank ts j c)as [E [Pack [Ht Len]]].
 set(t:=tree ts j c);set(h:=home ts j);set(u:=RadixGatherDirectory.addresses h t);
 fold t h in E,Pack,Ht,Len.
 destruct(RadixScatterNextInputs.directories ts j c)as (_ & Cap & qq & ss & Dir & _ & Content & _);fold h in Cap.
 assert(B:RadixGatherDirectory.original u=t)by(apply RadixGatherDirectory.numbered_shape).
 assert(N:length(seq_of t)<=2^h)by(now rewrite Len).
 assert(Req:RadixGatherDirectoryBatch.entries h t=slots c(S h)(catalog_bank ts)(padded_atlas ts)(2^j) 0 (parents ts j)).
 { unfold RadixGatherDirectoryBatch.entries;rewrite Len,E;exact(requests c h (catalog_bank ts)(padded_atlas ts)(2^j)(parents ts j) 0). }
 assert(CQ:seq_of(fst(RadixGatherDirectory.built u))=RadixScatterNextInputs.query_rows ts j c).
 { rewrite (@RadixGatherDirectoryBatch.seq_dirs h u (RadixGatherDirectory.addressed_width h t)).
   unfold u;rewrite RadixGatherDirectory.numbered_payloads by exact N;rewrite Len,E.
   exact(qrows c h (catalog_bank ts)(padded_atlas ts)(2^j)(parents ts j)0). }
 assert(P:Some(fst(RadixGatherDirectory.built u))=Some qq).
 { rewrite <-Dir;unfold RadixScatterNextInputs.request_directory;fold h;rewrite <-CQ.
   apply canonical_queries;now rewrite B. }
 injection P as Q;unfold RadixCatalogLoad.batch_of,layer,RadixGatherDirectoryBatch.batch,RadixStoredLevel.batch;
 cbn [RadixCatalogLoad.h RadixCatalogLoad.descriptors];fold t h u;
 f_equal;[exact Req|unfold RadixStoredLevel.directory;rewrite Dir;exact Q].
Qed.
Print Assumptions instruction_agrees.
