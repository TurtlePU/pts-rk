From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixOccurrenceGroups RadixLevelGather
 RadixScatterNextInputs RadixStoredRead RadixStoredLevel RadixCatalogDescriptors RadixCatalogLoad RadixCatalogRun.
From PTSrk.ExplicitPTS.research Require SparseViewNames RadixGatherDirectory RadixGatherDirectoryBatch RadixGatherNames
 RadixRankBits RadixRankPorts RadixLevelDriver RadixLevelRun RadixLevelHost RadixLevelNames RadixScatterNext RadixCatalog.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition origins(data_:list nat):=map SparseViewNames.Original(seq 0(S(length data_))).
Definition home data_:=Nat.log2_up(S(length(origins data_))).
Definition sources c data_ j:=map(RadixCatalogDescriptors.addresses c data_ [] (2^j))(origins data_).
Definition bank c data_ j:=match pack_rows(home data_)(sources c data_ j)with
 |Some u=>u|None=>Leaf(RadixGatherDirectory.Descriptor [] [] [])end.
Definition stage c data_ j:=RadixCatalogLoad.Layer(home data_)(bank c data_ j).
Definition plain data_ j:=gathered_levels data_ 0 [] j.
Definition saved c data_ j:=map(RadixLevelNames.saved_name c)(plain data_ j).
Lemma sites data_ w:SparseViewNames.sites data_ [] w=origins data_.
Proof. unfold SparseViewNames.sites;cbn [length seq flat_map];apply app_nil_r. Qed.
Lemma row_bound data_ j:Forall(fun s=>site_limit s<=length data_)(map fst(plain data_ j)).
Proof. pose proof (RadixPaddedGather.gathered_domain data_ 0 [] j)as P;rewrite sites in P.
 eapply Permutation_Forall;[exact(Permutation_sym P)|];unfold origins;rewrite Forall_map;apply Forall_forall;intros i X;apply in_seq in X;cbn;lia.
Qed.
Lemma children_bound data_ w:Forall(fun s=>site_limit s<=length data_)(destinations data_ [] w(origins data_)).
Proof. unfold origins;generalize(seq 0(S(length data_)));intro ids;induction ids as [|i rest IH];[constructor|].
 cbn [map destinations flat_map List.app];constructor;[apply Nat.le_min_r|];constructor;[apply Nat.le_min_r|exact IH]. Qed.
Lemma uniform data_ j:consistent(plain data_ j).
Proof. destruct j;unfold plain;cbn [gathered_levels];[|rewrite gathered_level_exact;apply labelled_consistent].
 intros s n I;cbn [SparseViewNames.build] in I|-*;apply in_map_iff in I as [q [E M]];
 injection E as <- <-;now apply SparseViewNames.read_mapped.
Qed.
Lemma packed_bank c data_ j:let h:=home data_ in let t:=bank c data_ j in
 seq_of t=sources c data_ j /\ Some t=pack_rows h(seq_of t) /\ height t<=h.
Proof.
 intros h t. assert(C:length(sources c data_ j)<=2^h)by(unfold sources;rewrite length_map;apply Nat.lt_le_incl,home_space).
 pose proof(@pack_rows_contents _ h(sources c data_ j)C)as E;pose proof(@pack_rows_height _ h(sources c data_ j))as H.
 unfold t,bank;fold h;destruct(pack_rows h(sources c data_ j))as [u|]eqn:R.
 - cbn [opt_contents]in E;cbn [opt_height]in H;rewrite E;split;[reflexivity|auto].
 - assert(L:length(sources c data_ j)>0)by(unfold sources,origins;rewrite !length_map,length_seq;lia).
   apply(f_equal (@length _))in E;cbn [opt_contents length]in E;lia.
Qed.
Lemma size data_:length(origins data_)=S(length data_).
Proof. unfold origins;rewrite length_map,length_seq;reflexivity. Qed.
Lemma valid c data_ j f:S(length data_)<=2^f->RadixCatalogLoad.valid(aw c)f(stage c data_ j).
Proof. intro X;destruct(packed_bank c data_ j)as [E [Pack H]];split;[exact Pack|].
 unfold stage;cbn [RadixCatalogLoad.descriptors RadixCatalogLoad.h];rewrite E;unfold sources;rewrite length_map;split.
 - apply Nat.lt_le_incl,home_space.
 - split;[now rewrite size|];rewrite Forall_map;apply Forall_forall;intros s _;repeat split;apply bits_length.
Qed.
Lemma good c data_ j f:S(length data_)<=2^f->RadixLevelDriver.good (aw c) f (batch_of(stage c data_ j)).
Proof. intro Fit;destruct(@valid c data_ j f Fit)as [_ [Cap [F W]]];apply RadixGatherDirectoryBatch.ready;assumption. Qed.
Lemma agrees c f data_ j t:length data_<2^c->names t=saved c data_ j->
 RadixScatterNext.address_width t(aw c)->RadixRankBits.width t f->
 RadixLevelDriver.mathematical (aw c) f t(batch_of(stage c data_ j))=saved c data_(S j).
Proof.
 intros C Names Addr Width;set(p:=bank c data_ j);set(h:=home data_);set(st:=batch_of(stage c data_ j)).
 destruct(packed_bank c data_ j)as [Rows [P H]];fold p h in Rows,P,H.
 assert(N:length(seq_of p)=length(origins data_))by(rewrite Rows;unfold sources;apply length_map).
 assert(Req:RadixLevelDriver.requests st=RadixGatherNames.slots c(S h)data_ [] (2^j) 0(origins data_)).
 { change(RadixGatherDirectoryBatch.entries h p=RadixGatherNames.slots c(S h)data_ [] (2^j) 0(origins data_));unfold RadixGatherDirectoryBatch.entries;rewrite N,Rows;
   exact(RadixCatalogDescriptors.requests c h data_ [] (2^j)(origins data_)0). }
 assert(QW:Forall(fun r:list bool*list bool=>length(fst r)=aw c)(seq_of(RadixLevelDriver.queries st))).
 { assert(F:S(length data_)<=2^h)by(rewrite <-(size data_);apply Nat.lt_le_incl,home_space).
   pose proof(@good c data_ j h F)as [_ [_ [_ [Q _]]]];exact Q. }
 unfold saved,plain;cbn [gathered_levels];rewrite gathered_level_exact,sites.
 unfold RadixLevelDriver.mathematical;fold st;rewrite Req;apply stored_pairs;
   [exact Names|apply uniform| | |exact Addr|exact Width|exact QW].
 - pose proof(row_bound data_ j)as Bound;rewrite Forall_map in Bound;eapply Forall_impl;[|exact Bound];intros x L;exact(Nat.le_lt_trans _ _ _ L C).
 - eapply Forall_impl;[|apply children_bound];intros x L;exact(Nat.le_lt_trans _ _ _ L C).
Qed.
Print Assumptions agrees.
