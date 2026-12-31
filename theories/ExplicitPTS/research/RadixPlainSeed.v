From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixOccurrenceGroups RadixCatalogRun RadixCatalogLoad
 RadixPlainLevels RadixPlainRun RadixLevelGather RadixPlainKeys.
From PTSrk.ExplicitPTS.research Require RadixGatherSeed RadixGatherSeedHost RadixLevelHost RadixLevelRun RadixLevelDriver
 RadixScatterNext RadixRankPorts RadixRankBits RadixGroups.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition packed f data_:=pack_rows(RadixPlainLevels.home data_)(map(digits f)data_).
Lemma contents f data_:opt_contents(packed f data_)=map(digits f)data_.
Proof. apply pack_rows_contents;rewrite length_map;assert(F:length(origins data_)<2^RadixPlainLevels.home data_)by apply home_space.
 rewrite size in F;lia. Qed.
Definition stages c data_ j:=rev(map(RadixPlainLevels.stage c data_)(seq 0 j)).
Definition start {A:Set} c f data_ j acc(o:term RadixLevelHost.symbol A):=
 RadixCatalogLoad.go(aw c)f(stages c data_ j)[] (launch f c(packed f data_)acc o).
Lemma seed_spec data_ c f:
 let p:=packed f data_ in let t:=RadixGatherSeed.level_zero c f p in let k:=S(length data_) in
 let l:=RadixPlainRun.limit c f data_ in k<=2^c->Forall(fun x=>x<2^f)data_->
 names t=saved c data_ 0 /\ layout(aw c)f k l t /\
 Forall(fun x:list bool=>length x=f)(opt_contents p).
Proof.
 intros p t k l Cap Fit;pose proof(contents f data_)as E;fold p in E.
 assert(W:Forall(fun x:list bool=>length x=f)(opt_contents p))by(rewrite E,Forall_map;apply Forall_forall;intros;apply digits_length).
 assert(V:map number(opt_contents p)=data_).
 { rewrite E,map_map;rewrite <-(map_id data_)at 2;apply map_ext_in;intros x I;apply digits_number;exact(proj1(Forall_forall _ _)Fit _ I). }
 set(row:=RadixGatherSeed.pad f p);pose proof(RadixGatherSeed.padded_contents f p)as PE;fold row in PE.
 assert(RW:Forall(fun x:list bool=>length x=f)(seq_of row))by(rewrite PE,Forall_app;split;[exact W|constructor;[apply repeat_length|constructor]]).
 destruct(@RadixGatherSeedHost.swapped_layout c f(RadixGatherSeed.numbered c row)(RadixGatherSeed.number_width _ _)
   (RadixGatherSeed.tokens_numbered _ _ RW))as [A [F [H N]]];fold t in A,F,H,N.
 destruct(RadixGatherSeed.rank_shape row c)as [K D].
 assert(EL:length(opt_contents p)=length data_)by(etransitivity;[exact(f_equal (@length _) E)|apply length_map]).
 assert(R:leaves row=k).
 { rewrite <-seq_length;etransitivity;[exact(f_equal (@length _) PE)|];rewrite length_app;exact(eq_trans(f_equal(fun x=>x+1) EL)(Nat.add_1_r _)). }
 assert(Hp:height row<=S(RadixPlainLevels.home data_)).
 { pose proof(@pack_rows_height _ (RadixPlainLevels.home data_)(map(digits f)data_))as HT;change(opt_height p<=RadixPlainLevels.home data_)in HT.
   unfold row,RadixGatherSeed.pad;destruct p;cbn [height opt_height]in HT|-*;[rewrite Nat.max_0_r;apply le_n_S,HT|lia]. }
 destruct(widths c f data_)as [_ [_ Hb]];split.
 - pose proof(@RadixGatherSeed.initial_names c f p [] RadixGroups.radix_pair_rank ltac:(eapply Nat.le_trans;[apply Nat.eq_le_incl;exact(f_equal S EL)|exact Cap]))as Names.
   unfold names;etransitivity;[exact Names|];etransitivity;
   [exact(f_equal(fun ds=>map(fun '(s,n)=>(bits c s,n))(SparseViewNames.build ds 0 [] RadixGroups.radix_pair_rank 0))V)|].
   unfold saved,plain;cbn [gathered_levels];apply map_ext;intros [s n];reflexivity.
 - split;[|exact W];split;[exact A|split;[exact F|split]].
   + eapply Nat.eq_le_incl;exact(eq_trans N(eq_trans K R)).
   + eapply Nat.le_trans;[apply Nat.eq_le_incl;exact(eq_trans H D)|];eapply Nat.le_trans;[exact Hp|fold l in Hb;lia].
Qed.
Definition entry_rounds f c h:=1+(3*h+1)+1+(1+c*(6*h+5))+(3*h+3*c+f+5)+1.
Definition entry_work f c k:=1+4*k+1+(1+c*(8*k+3))+(3*c+f+8)*k+1.
Theorem run {A:Set} c f data_ j acc(o:term RadixLevelHost.symbol A):
 let k:=S(length data_) in let l:=RadixPlainRun.limit c f data_ in
 k<=2^c->k<=2^f->Forall(fun x=>x<2^f)data_->
 let items:=stages c data_ j in let src:=RadixGatherSeed.pad f(packed f data_) in
 exists last hs d w,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table(start c f data_ j acc o)d w
 (RadixLevelDriver.exit_ last(RadixLevelRun.stack hs acc)o) /\
 map names hs=map(saved c data_)(seq 0 j) /\ names last=saved c data_ j /\
 Forall(layout(aw c)f k l)hs /\ layout(aw c)f k l last /\
 d<=3+sum(fun i=>rounds i(aw c))items+entry_rounds f c(height src)+(2+j*(1000*(l+2)^2)) /\
 w<=3+sum(fun i=>work i(aw c))items+entry_work f c(leaves src)+(2+j*(1000*(k+1)*(l+2))).
Proof.
 intros k l C F Fit items src;set(p:=packed f data_);set(t:=RadixGatherSeed.level_zero c f p);set(a:=aw c).
 destruct(@seed_spec data_ c f C Fit)as [Names [Shape Width]].
 assert(V:Forall(RadixCatalogLoad.valid a f)items).
 { unfold items,stages;apply Forall_rev;rewrite Forall_map;apply Forall_forall;intros;apply RadixPlainLevels.valid;exact F. }
 destruct(@RadixCatalogLoad.load A a f f c p items V [] acc o)as [d [v [Go [RD WV]]]].
 assert(Prog:rev(map batch_of items)++[]=script c data_ 0 j)by(unfold items,stages,script;rewrite map_rev,rev_involutive,app_nil_r,map_map;reflexivity).
 rewrite Prog in Go;set(loop:=RadixLevelDriver.loop(RadixLevelDriver.program a f(script c data_ 0 j))acc o).
 destruct(@RadixGatherSeedHost.token_seed A f c p loop Width)as [r [s [Seed [R S]]]].
 destruct(@RadixPlainRun.levels A c f data_ ltac:(unfold k in C;lia) F j 0 t acc o Names Shape)
 as (last & hs & e & z & End & Hist & Last & All & Full & E & Z).
 exists last,hs,(d+(r+e)),(v+(s+z));split.
 - eapply RAMPortTrace.link;[exact Go|];eapply RAMPortTrace.link;[exact Seed|exact End].
 - split;[exact Hist|];split;[exact Last|];split;[exact All|];split;[exact Full|].
   change(r<=entry_rounds f c(height src))in R;change(s<=entry_work f c(leaves src))in S.
   split.
   + rewrite Nat.add_assoc;apply Nat.add_le_mono;[apply Nat.add_le_mono;[exact RD|exact R]|exact E].
   + rewrite Nat.add_assoc;apply Nat.add_le_mono;[apply Nat.add_le_mono;[exact WV|exact S]|exact Z].

Qed.
Print Assumptions run.
