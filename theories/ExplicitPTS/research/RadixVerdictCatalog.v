From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixVerdictRoots SparseViewNames.
From PTSrk.ExplicitPTS.research Require RadixVerdictBank RadixVerdictHost RadixLevelHost RadixCatalog RadixLevelGather
 RadixLevelNames RadixStoredRead RadixScatterNext RadixRankBits AdaptiveMarker.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition query:=(nat*ClosedTarget.tree)%type.
Definition test:=(query*query)%type.
Definition chosen_id ts (q:query):=match nth_error(RadixCatalog.directory 0(RadixCatalog.located 0 ts))(fst q) with
 |Some(base,groups)=>base+RadixCatalog.chosen(AdaptiveMarker.embed(snd q))groups|None=>0 end.
Definition entry ts (q:query):=let i:=chosen_id ts q in
 Root(resolve(RadixCatalog.catalog_bank ts)(RadixCatalog.padded_atlas ts)(2^RadixCatalog.exponent ts)(Window i 0))
 (extent(nth i(RadixCatalog.atlas_views ts)[])).
Definition pair_entry ts (p:test):=(entry ts(fst p),entry ts(snd p)).
Definition live (ts:list ClosedTarget.tree)(p:test):=fst(fst p)<length ts /\ fst(snd p)<length ts.
Definition outcome ts old(p:test):=RadixCatalog.equal_queries(RadixCatalog.finish_catalog ts old)
 (fst(fst p))(fst(snd p))(snd(fst p))(snd(snd p)).
Lemma selected ts old q:fst q<length ts->let root:=entry ts q in
 RadixCatalog.query(RadixCatalog.finish_catalog ts old)(fst q)(snd q)=Some(extent_of root,read_name old(site_of root)).
Proof. destruct q as [id v];cbn [fst snd];intro Size.
 destruct(nth_error ts id)as [x|]eqn:E;[|apply nth_error_None in E;lia].
 destruct(@RadixCatalog.locate_input ts 0 id x E)as [pos L].
 destruct(@RadixCatalog.directory_select (RadixCatalog.operands_size ts) (RadixCatalog.located 0 ts) 0 id x pos v L)
 as [base [Dir [i [Off V]]]];cbn [Nat.add]in Off.
 unfold entry,chosen_id,RadixCatalog.query,RadixCatalog.finish_catalog;cbn [fst snd];rewrite Dir,<-Off.
 change (nth_error (RadixCatalog.atlas_views ts) i=Some (RadixComparison.view_of v x pos (RadixCatalog.operands_size ts)))in V.
 rewrite (@RadixCatalog.attach_at _ _ 0 i _ V);cbn [extent_of site_of];rewrite <-(@nth_error_nth _ _ _ _ [] V);reflexivity.
Qed.
Lemma agreement ts old p:live ts p->agree old(pair_entry ts p)=outcome ts old p.
Proof. destruct p as [q r];intros [L R];unfold outcome,RadixCatalog.equal_queries,pair_entry,agree,names_match,lengths_match;cbn [fst snd];
 rewrite (@selected ts old q L),(@selected ts old r R);apply andb_comm. Qed.
Theorem run {A:Set} ts old f coord h t(todo:rope test)(o:term RadixLevelHost.symbol A):
 let ps:=rmap(pair_entry ts)todo in let xs:=seq_of ps in let a:=RadixLevelGather.aw coord in let lens:=rmap(extent_test f)ps in
 RadixRankBits.result t=map(RadixLevelNames.saved_name coord)old ->RadixStoredRead.consistent old->
 Forall(fun p:site*nat=>RadixLevelGather.site_limit(fst p)<2^coord)old ->
 RadixScatterNext.address_width t a ->RadixRankBits.width t f ->Forall(RadixVerdictRoots.fits f coord)xs ->
 Forall(live ts)(seq_of todo)->length(seq_of todo)<=2^h->
 exists q d w,packed coord h xs=Some q /\ height q<=S h /\
 RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table (RadixVerdictBank.start a f h t q lens o)d w
 (RadixVerdictHost.answer(forallb(outcome ts old)(seq_of todo))o) /\
 d<=RadixVerdictBank.rounds a f h t q lens /\ w<=RadixVerdictBank.work a f h t q(length(seq_of todo))lens.
Proof.
 intros ps xs a lens Data Old Limits Addr Width Fit Tests Cap.
 assert(N:length xs=length(seq_of todo)) by(unfold xs,ps;rewrite mapped_contents,length_map;reflexivity).
 assert(C:length xs<=2^h)by(rewrite N;exact Cap).
 destruct(@RadixVerdictRoots.run A f coord h old t ps o Data Old Limits Addr Width Fit C)
 as [q [d [w [Q [H [Go [D W]]]]]]];fold xs a lens in Q,Go,D,W;change (w<=RadixVerdictBank.work a f h t q(length xs)lens)in W;rewrite N in W.
 assert(B:forallb(agree old)xs=forallb(outcome ts old)(seq_of todo)).
 { unfold xs,ps;rewrite mapped_contents,RadixVerdictHost.every_map;clear -Tests;induction Tests;cbn [forallb];[reflexivity|f_equal;[apply agreement,H|apply IHTests]]. }
 exists q,d,w;split;[exact Q|];split;[exact H|];split;[rewrite <-B;exact Go|auto].
Qed.
Print Assumptions run.
