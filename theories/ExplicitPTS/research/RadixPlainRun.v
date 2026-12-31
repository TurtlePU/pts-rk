From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPlainLevels RadixLevelGather
 RadixCatalogLoad RadixCatalogRun RadixLevelRun RadixLevelDriver.
From PTSrk.ExplicitPTS.research Require RadixGatherDirectory RadixGatherDirectoryBatch RadixGatherSeed
 RadixGatherSeedHost RadixLevelHost RadixRankBits RadixRankPorts RadixScatterNext RadixLevelNames RadixGroups.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation h:=RadixPlainLevels.home.
Local Abbreviation head:=RadixPlainLevels.stage.
Local Abbreviation height_:=RadixRankPorts.height.
Local Abbreviation count:=RadixRankPorts.leaves.
Definition script c data_ j steps:=map(fun i=>batch_of(head c data_ i))(seq j steps).
Definition limit c f data_:=Nat.max(aw c)(Nat.max f(h data_)).
Lemma widths c f data_:let l:=limit c f data_ in aw c<=l /\ f<=l /\ h data_<=l.
Proof. unfold limit;lia. Qed.
Lemma structure t:leaves(fst(RadixGatherDirectory.built t))=2*leaves(RadixGatherDirectory.original t) /\
 height(fst(RadixGatherDirectory.built t))=S(height(RadixGatherDirectory.original t)).
Proof.
 induction t as [b bs x|c a v l [L T] r [R H]];[split;reflexivity|].
 cbn [RadixGatherDirectory.built RadixGatherDirectory.dir_join RadixGatherDirectory.original fst leaves height].
 rewrite L,R,T,H,Nat.succ_max_distr;split;[lia|reflexivity].
Qed.
Lemma bounded_stage c f data_ j:bounded (S(length data_))(limit c f data_)(batch_of(head c data_ j)).
Proof.
 destruct(@widths c f data_)as [_ [_ Hb]].
 destruct(RadixPlainLevels.packed_bank c data_ j)as [Seq [_ H]].
 set(t:=RadixPlainLevels.bank c data_ j);set(home:=h data_);fold t home in Seq,H.
 destruct(structure(RadixGatherDirectory.addresses home t))as [Q D].
 destruct(RadixGatherDirectory.numbered_shape home t)as [O _];rewrite O in Q,D.
 assert(K:leaves t=S(length data_))by(rewrite <-seq_length,Seq;unfold sources;rewrite length_map;apply size).
 unfold bounded,batch_of,head,RadixGatherDirectoryBatch.batch;cbn [RadixCatalogLoad.descriptors RadixCatalogLoad.h RadixLevelDriver.home requests queries].
 fold t home;split;[exact Hb|split;[rewrite RadixGatherDirectoryBatch.entries_count,seq_length;exact(Nat.eq_le_incl _ _ K)|split]].
 - eapply Nat.le_trans;[apply Nat.eq_le_incl;exact Q|];rewrite K;reflexivity.
 - eapply Nat.le_trans;[apply Nat.eq_le_incl;exact D|];lia.
Qed.
Section Plain.
Context {A:Set}(c f:nat)(data_:list nat).
Let k:=S(length data_).
Let l:=limit c f data_.
Hypothesis addr: length data_<2^c.
Hypothesis capacity:k<=2^f.
Theorem levels steps:forall j t acc(o:term RadixLevelHost.symbol A),
 names t=saved c data_ j->layout(aw c)f k l t->
 exists last hs d w,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table
 (RadixLevelDriver.start (aw c)f t(script c data_ j steps)acc o)d w (exit_ last(stack hs acc)o) /\
 map names hs=map(saved c data_)(seq j steps) /\ names last=saved c data_(j+steps) /\
 Forall(layout(aw c)f k l)hs /\ layout(aw c)f k l last /\
 d<=2+steps*(1000*(l+2)^2) /\ w<=2+steps*(1000*(k+1)*(l+2)).
Proof.
 induction steps as [|s IH];intros j t acc o Names Shape.
 - exists t,[],2,2;split;[apply stopping|];rewrite Nat.add_0_r;split;[reflexivity|split;[exact Names|split;[constructor|split;[exact Shape|split;reflexivity]]]].
 - set(b:=batch_of(head c data_ j));set(tail:=script c data_(S j)s).
   destruct Shape as [Ad [W [K H]]].
   destruct(@RadixLevelDriver.one_level (aw c) f A t b tail acc o (@RadixPlainLevels.good c data_ j f capacity) Ad W)
     as (u & d & v & Go & Stored & AU & WU & KU & HU & RD & RV).
   assert(Next:names u=saved c data_(S j))by(etransitivity;[exact Stored|exact(@agrees c f data_ j t addr Names Ad W)]).
   destruct(widths c f data_)as [C [F Hb]];fold l in C,F,Hb.
   pose proof(@bounded_stage c f data_ j)as B;change(bounded k l b)in B.
   destruct(@allowance (aw c)f k l t b C F B K H)as [D V].
   destruct B as [Home [Size _]].
   assert(SH:layout(aw c)f k l u)by(split;[exact AU|split;[exact WU|split;[eapply Nat.le_trans;[apply Nat.eq_le_incl;exact KU|exact Size]|eapply Nat.le_trans;[exact HU|lia]]]]).
   destruct(IH (S j)u (keep t acc)o Next SH)as (last & hs & e & z & End & Hist & Last & All & Full & E & Z).
   exists last,(t::hs),(d+e),(v+z);split;[eapply RAMPortTrace.link;[exact Go|exact End]|].
   split;[cbn [map seq];apply f_equal2;assumption|];split;[replace(j+S s)with(S j+s)by lia;exact Last|].
   split;[constructor;[repeat split;assumption|exact All]|];split;[exact Full|];cbn [Nat.mul];split;lia.
Qed.
End Plain.
Print Assumptions levels.
