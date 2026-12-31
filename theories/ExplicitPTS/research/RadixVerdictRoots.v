From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixVerdict SparseViewNames.
From PTSrk.ExplicitPTS.research Require RadixVerdictBank RadixVerdictHost RadixLevelHost RadixGatherPairPorts RadixGatherPairHost
 RadixScatterPair RadixScatterPairPorts RadixGatherReads RadixDenseRows RadixStoredRead RadixLevelNames RadixGatherPorts
 RadixScatterNextInputs RadixScatterNext RadixLevelGather RadixRankBits RadixOccurrenceGroups RadixCatalog.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Record root:Set:=Root {site_of:site;extent_of:nat}.
Definition pair:=(root*root)%type.
Definition fits f coord (p:pair):=extent_of(fst p)<2^f /\ extent_of(snd p)<2^f /\
 RadixLevelGather.site_limit(site_of(fst p))<2^coord /\ RadixLevelGather.site_limit(site_of(snd p))<2^coord.
Definition extent_test f(p:pair):=encode(true::digits f(extent_of(fst p)))(true::digits f(extent_of(snd p))).
Definition names_match old(p:pair):=read_name old(site_of(fst p))=?read_name old(site_of(snd p)).
Definition lengths_match(p:pair):=extent_of(fst p)=?extent_of(snd p).
Definition agree old p:=names_match old p&&lengths_match p.
Fixpoint sites(xs:list pair):list site:=match xs with []=>[]|(l,r)::tl=>site_of l::site_of r::sites tl end.
Fixpoint reqs coord h j(xs:list pair):list RadixGatherPairPorts.requests:=match xs with []=>[]|(l,r)::tl=>
 ((RadixLevelGather.query coord h j(site_of l),RadixLevelGather.query coord h(S j)(site_of r)),[])::
 reqs coord h(S(S j))tl end.
Definition directory coord h i xs:=RadixScatterNextInputs.numbered_queries coord h i(sites xs).
Definition packed coord h xs:=RadixOccurrenceGroups.pack_rows(S h)(directory coord (S h) 0 xs).
Lemma sites_count xs:length(sites xs)=2*length xs.
Proof. induction xs as [|[a b] xs IH];cbn;lia. Qed.
Lemma reqs_count coord h xs:forall j,length(reqs coord h j xs)=length xs.
Proof. induction xs as [|[a b] xs IH];intro;cbn [length reqs];auto. Qed.
Lemma wire_targets coord h xs:forall j,map(fun p:bytes*bytes=>true::fst p++snd p)(directory coord h j xs)=
 RadixGatherPairPorts.requested(reqs coord h j xs).
Proof. induction xs as [|[a b] xs IH];intro j;[reflexivity|]. unfold directory in *;cbn [reqs sites
 RadixScatterNextInputs.numbered_queries RadixGatherPairPorts.requested RadixScatterPair.children map fst snd];rewrite IH;reflexivity. Qed.
Lemma match_bits x y:length x=length y->RadixReplyValues.same_bits x y=(number x=?number y).
Proof. intro W;apply Bool.eq_true_iff_eq;rewrite RadixGatherReads.identical,Nat.eqb_eq;apply iff_sym,RadixDenseRows.numbers_faithful,W. Qed.
Lemma length_test f coord p:fits f coord p->equal(extent_test f p)=lengths_match p /\ row_width f(extent_test f p).
Proof. intros [L [R _]];unfold equal,extent_test,lengths_match,row_width,encode;cbn [hd tl fields];
 rewrite eq_digits,match_bits by(rewrite !digits_length;reflexivity).
 rewrite !digits_number by assumption;rewrite length_combine,!digits_length,Nat.min_id;auto. Qed.
Lemma child_test f coord old t q h i l r:
 RadixRankBits.result t=map(RadixLevelNames.saved_name coord)old->RadixStoredRead.consistent old->
 Forall(fun p:site*nat=>RadixLevelGather.site_limit(fst p)<2^coord)old ->
 RadixScatterNext.address_width t (RadixLevelGather.aw coord)->RadixRankBits.width t f ->
 Forall(fun p:bytes*bytes=>length(fst p)=RadixLevelGather.aw coord)(seq_of q)->fits f coord(l,r)->
 let a:=RadixLevelGather.aw coord in let xs:=seq_of(RadixScatterNextInputs.raw t q) in
 let req:RadixGatherPairPorts.requests:=((RadixLevelGather.query coord h i (site_of l),RadixLevelGather.query coord h(S i)(site_of r)),[]) in
 equal(RadixVerdictHost.check_record(RadixGatherPairPorts.make_record a f(RadixScatterNextInputs.key_field a)(RadixScatterNextInputs.tag_field a)xs req))=names_match old(l,r).
Proof.
 intros Data Old Limits Addr Width Q [_ [_ [L R]]] a xs req.
 pose proof(@RadixScatterNextInputs.raw_sizes a f t q Addr Width Q)as Sizes.
 set(ch:=RadixGatherPairPorts.child_response a f(RadixScatterNextInputs.key_field a)(RadixScatterNextInputs.tag_field a)xs).
 set(lq:=RadixLevelGather.query coord h i(site_of l));set(rq:=RadixLevelGather.query coord h(S i)(site_of r)).
 change (eqfields(combine(snd(ch lq))(snd(ch rq)))=(read_name old(site_of l)=?read_name old(site_of r))).
 assert (W:forall q0,length(snd(ch q0))=f) by(intro;apply(@RadixGatherPairPorts.child_width a a f _ _ xs _ Sizes)).
 rewrite eq_digits,match_bits by(now rewrite !W).
 apply f_equal2;[exact(@RadixStoredRead.child coord f old t q h i (site_of l) Data Old Limits L Addr Q)|
 exact(@RadixStoredRead.child coord f old t q h (S i) (site_of r) Data Old Limits R Addr Q)].
Qed.
Lemma numeric_exact f coord old t q h xs:
 RadixRankBits.result t=map(RadixLevelNames.saved_name coord)old->RadixStoredRead.consistent old->
 Forall(fun p:site*nat=>RadixLevelGather.site_limit(fst p)<2^coord)old ->
 RadixScatterNext.address_width t (RadixLevelGather.aw coord)->RadixRankBits.width t f ->
 Forall(fun p:bytes*bytes=>length(fst p)=RadixLevelGather.aw coord)(seq_of q)->Forall(fits f coord)xs->
 forall i, let a:=RadixLevelGather.aw coord in RadixVerdictHost.numeric a f(RadixScatterNextInputs.key_field a)(RadixScatterNextInputs.tag_field a)
 (seq_of(RadixScatterNextInputs.raw t q))(reqs coord h i xs)=forallb(names_match old)xs.
Proof.
 intros Data Old Limits Addr Width Q All;induction All as [|[l r] tl Fit W IH];intro i;[reflexivity|].
 cbn [reqs RadixVerdictHost.numeric forallb] in *;apply f_equal2;[exact(@child_test f coord old t q h i l r Data Old Limits Addr Width Q Fit)|exact(IH (S(S i)))].
Qed.
Lemma combine_matches old xs:forallb(names_match old)xs&&forallb lengths_match xs=forallb(agree old)xs.
Proof. induction xs;[reflexivity|cbn [forallb agree];rewrite <-IHxs;unfold agree at 1;destruct(names_match old a),(lengths_match a),(forallb(names_match old)xs),(forallb lengths_match xs);reflexivity]. Qed.
Lemma lens_exact f coord t:Forall(fits f coord)(seq_of t)->
 let lens:=rmap(extent_test f)t in all lens=forallb lengths_match(seq_of t) /\ Forall(row_width f)(seq_of lens).
Proof. intros Fits lens;unfold lens;rewrite RadixVerdict.all_rows,mapped_contents,RadixVerdictHost.every_map,Forall_map.
 induction Fits as [|x xs H T IH];[split;constructor|];destruct IH as [IH W],(length_test H)as [E F];cbn [forallb];rewrite E,IH;split;auto. Qed.

Theorem run {A:Set} f coord h old t parents(o:term RadixLevelHost.symbol A):
 let xs:=seq_of parents in let a:=RadixLevelGather.aw coord in let lens:=rmap(extent_test f)parents in
 RadixRankBits.result t=map(RadixLevelNames.saved_name coord)old ->RadixStoredRead.consistent old ->
 Forall(fun p:site*nat=>RadixLevelGather.site_limit(fst p)<2^coord)old ->
 RadixScatterNext.address_width t a ->RadixRankBits.width t f ->Forall(fits f coord)xs ->length xs<=2^h ->
 exists q d w,packed coord h xs=Some q /\ height q<=S h /\
 RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table (RadixVerdictBank.start a f h t q lens o)d w
 (RadixVerdictHost.answer(forallb(agree old)xs)o) /\
 d<=RadixVerdictBank.rounds a f h t q lens /\ w<=RadixVerdictBank.work a f h t q(length xs)lens.
Proof.
 intros xs a lens Data Old Limits Addr Width Fit Capacity.
 set(rows:=directory coord(S h)0 xs);assert(N:length rows=2*length xs)by(unfold rows,directory;rewrite RadixScatterNextInputs.numbered_length,sites_count;reflexivity).
 pose proof(@RadixOccurrenceGroups.pack_rows_contents _ (S h) rows ltac:(rewrite N;cbn [Nat.pow];lia))as Rows.
 pose proof(@RadixOccurrenceGroups.pack_rows_height _ (S h)rows)as H.
 change(opt_contents(packed coord h xs)=rows)in Rows;change(opt_height(packed coord h xs)<=S h)in H.
 assert (Non:0<length xs)by(unfold xs;rewrite seq_length;apply positive_leaves).
 destruct(packed coord h xs)as [q|]eqn:P;[|cbn [opt_contents]in Rows;apply(f_equal (@length (bytes*bytes)))in Rows;cbn in Rows;lia].
 cbn [opt_contents opt_height]in Rows,H.
 assert(G:Forall(fun x:bytes*bytes=>length(fst x)=a)(seq_of q)).
 { rewrite Rows;eapply Forall_impl;[|apply RadixScatterNextInputs.numbered_fields];intros x E;apply E. }
 assert(Home:map snd(seq_of q)=map(digits(S h))(seq 0(leaves q))).
 { rewrite Rows;unfold rows,directory;rewrite RadixScatterNextInputs.numbered_homes,sites_count,<-seq_length,Rows,N;reflexivity. }
 set(rs:=reqs coord(S h)0 xs);assert(Size:length rs=length xs)by apply reqs_count.
 assert(Req:seq_of(RadixScatterNextInputs.raw_asks q)=RadixGatherPairPorts.requested rs)
 by(unfold RadixScatterNextInputs.raw_asks;rewrite mapped_contents,Rows;apply wire_targets).
 destruct(@lens_exact f coord parents Fit)as [Lens LW];fold xs lens in Lens,LW.
 destruct(@RadixVerdictBank.run A a f h t q rs lens o Addr Width G ltac:(lia) Req Home LW)as [d [w [Run T]]].
 rewrite Size in T;exists q,d,w;split;[reflexivity|];split;[exact H|];split;[|exact T].
 pose proof(@numeric_exact f coord old t q (S h) xs Data Old Limits Addr Width G Fit 0) as Eq.
 change (RadixVerdictHost.numeric a f (RadixScatterNextInputs.key_field a)(RadixScatterNextInputs.tag_field a)(seq_of(RadixScatterNextInputs.raw t q))rs=forallb(names_match old)xs) in Eq.
 unfold RadixVerdictBank.verdict in Run;rewrite Eq,Lens,combine_matches in Run;exact Run.
Qed.
Print Assumptions run.
