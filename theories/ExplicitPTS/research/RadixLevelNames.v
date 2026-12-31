From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOrder RadixGroups SparseViewNames RadixLevel
 RadixLevelGather RadixPaddedGather RadixConnectedLookup RadixGatherNames RadixFixedLevel.
From PTSrk.ExplicitPTS.research Require RadixReplyRows RadixGatherReads RadixGatherPairPorts RadixDenseRows RadixLevelStep RadixLevelRank RadixLevelHost RadixRankBits RadixRankPorts RadixScatterPairPorts.
Import ListNotations.
Set Implicit Arguments.
Lemma word_fixed f bs:length bs=f->digits f(number bs)=bs.
Proof. intros <-;apply(proj1(RadixDenseRows.numbers_faithful _ _ (digits_length _ _)));rewrite digits_number by apply word_range;reflexivity. Qed.
Lemma zip_fields {A B} (xs ys:list(A*B)):map fst xs=map fst ys->map snd xs=map snd ys->xs=ys.
Proof. revert ys;induction xs as [|[a b]xs IH];intros [|[c d]ys] X Y;try discriminate;[reflexivity|];injection X as -> X;injection Y as -> Y;f_equal;auto. Qed.

Section Sharing.
Context {X:Type}(key payload:X->list bool).
Definition saved (x:X):=(key x,payload x).
Definition tag (p:X*nat):=(saved(fst p),snd p).
Lemma labelled_map xs:forall r,label_rows (value (@fst (list bool)(list bool))) (map saved xs) r=map tag(label_rows(value key)xs r).
Proof.
 induction xs as [|x xs IH];intro r;[reflexivity|]. cbn [map label_rows];f_equal;rewrite IH;f_equal;f_equal.
 destruct xs;reflexivity.
Qed.
Definition rank_words f xs:=map (RadixDenseRows.strip (@snd (list bool)(list bool)))
  (label_rows (value (@fst (list bool)(list bool))) (sorted_values fst (2*f) xs) 0).
Lemma rank_saved f xs:rank_words f(map saved xs)=map (RadixDenseRows.strip payload)(label_rows(value key)(sorted_values key(2*f)xs)0).
Proof.
 unfold rank_words;rewrite (@sort_commutes _ _ saved key fst xs (2*f) ltac:(intro;reflexivity)),labelled_map,map_map.
 apply map_ext;intros [x n];reflexivity.
Qed.
End Sharing.

Definition key_pairs f (r:RadixLevel.row):=RadixLevel.key_field f r.
Definition site_field coord (r:RadixLevel.row):=RadixLevelGather.bits coord(fst r).
Definition saved_name coord (r:SparseViewNames.site*nat):=(RadixLevelGather.bits coord(fst r),snd r).

Lemma ranking_agreement coord f parents pair physical:
 Forall(fun r:RadixScatterPairPorts.record=>length(snd(fst(fst r)))=f /\ length(snd(snd(fst r)))=f)physical ->
 map semantic_pair physical=map pair parents ->
 map RadixLevelStep.site physical=map(RadixLevelGather.bits coord)parents ->
 RadixFixedLevel.fits f(input_rows parents pair) ->
 RadixLevelStep.names f physical=map(saved_name coord)(label_level parents pair).
Proof.
 intros Widths Pairs Sites Fit;set(logical:=input_rows parents pair).
 assert (Encoded:map(saved RadixLevelStep.pair_key RadixLevelStep.site)physical=
   map(saved(key_pairs f)(site_field coord))logical).
 { apply zip_fields.
   - rewrite !map_map.
     transitivity(map (pair_word f)(map semantic_pair physical)).
     + rewrite map_map;apply map_ext_in;intros [[l r] s] M.
       destruct(proj1(Forall_forall _ _)Widths _ M)as [L R].
       unfold saved,RadixLevelStep.pair_key,pair_word,semantic_pair;cbn [fst snd] in *;now rewrite !word_fixed by assumption.
     + rewrite Pairs;unfold logical,input_rows;rewrite !map_map;reflexivity.
   - unfold logical,input_rows;rewrite !map_map;exact Sites. }
 unfold RadixLevelStep.names;rewrite <-(@rank_saved _ RadixLevelStep.pair_key RadixLevelStep.site f physical),Encoded,rank_saved.
 unfold key_pairs,site_field;rewrite <-(@fixed_level f parents pair Fit),map_map;apply map_ext;intros [[s p] n];reflexivity.
Qed.

Theorem named_level coord f h data vs w old parents:
 let ds:=destinations data vs w parents in let xs:=RadixLevelGather.packets coord h old ds in
 let rs:=slots coord h data vs w 0 parents in
 let physical:=ranked_input coord f xs rs in let logical:=input_rows parents (successors data vs w old) in
 Forall(fun a:SparseViewNames.site*nat=>site_limit(fst a)<2^coord)old ->
 Forall(fun s=>site_limit s<2^coord)ds -> value_width old<=f ->
 RadixFixedLevel.fits f logical ->
 RadixLevelStep.names f physical=map(saved_name coord)(label_level parents(successors data vs w old)).
Proof.
 intros ds xs rs physical logical Old Ds Cap Fit.
 pose proof (@level_half_names coord f h data vs w old parents Old Ds Cap)as Pairs;fold ds xs rs physical in Pairs.
 assert (Sizes:Forall(RadixReplyRows.size_ok (aw coord) f (inspect coord)(field_value(aw coord)f))xs).
 { apply Forall_forall;intros x _;split;[apply RadixGatherReads.address_width|intro;apply field_width]. }
 apply ranking_agreement;[|exact Pairs| |exact Fit].
 - unfold physical,ranked_input;rewrite Forall_map;apply Forall_forall;intros [[l r]s] _;split;
   apply (@RadixGatherPairPorts.child_width (aw coord)(aw coord) f (inspect coord)(field_value(aw coord)f)xs _ Sizes).
 - unfold physical,ranked_input;rewrite map_map;change(map snd rs=map(RadixLevelGather.bits coord)parents);apply slot_sites.
Qed.
Print Assumptions named_level.

Definition level_input {A:Set} coord f h data vs w parents t (o:term RadixLevelHost.symbol A):=
 RadixLevelStep.address_start (aw coord)(aw coord) f h (inspect coord)(suffix(aw coord))(field_value(aw coord)f) t
   (slots coord (S h) data vs w 0 parents) o.
Theorem physical_level {A:Set} coord f h data vs w old parents t (o:term RadixLevelHost.symbol A):
 let ds:=destinations data vs w parents in let logical:=input_rows parents (successors data vs w old) in
 seq_of t=RadixLevelGather.packets coord (S h) old ds ->
 Forall(fun a:SparseViewNames.site*nat=>site_limit(fst a)<2^coord)old ->
 Forall(fun s=>site_limit s<2^coord)ds -> value_width old<=f -> RadixFixedLevel.fits f logical ->
 0<length parents<=2^h -> length parents<=2^f ->
 exists final d c,RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table (level_input coord f h data vs w parents t o)
   d c (RadixLevelRank.ranked final o) /\
 RadixRankBits.result final=map(saved_name coord)(label_level parents(successors data vs w old)) /\
 RadixRankBits.width final f /\ RadixRankPorts.leaves final=length parents /\ RadixRankPorts.height final<=h+2*f /\
 d<=RadixLevelStep.rounds (aw coord)(aw coord)f h (RadixPartition.height t) /\
 c<=RadixLevelStep.work (aw coord)(aw coord)f h (RadixPartition.leaves t)(length parents).
Proof.
 intros ds logical Packet Old Dst Value Fits Cap RankCap.
 set(rs:=slots coord (S h) data vs w 0 parents).
 assert(Count:length rs=length parents)by apply slot_count.
 assert(Sizes:Forall(RadixReplyRows.size_ok (aw coord) f (inspect coord)(field_value(aw coord)f))(seq_of t)).
 { apply Forall_forall;intros x _;split;[apply RadixGatherReads.address_width|intro;apply field_width]. }
 assert(Q:filter RadixLookup.ask(seq_of t)=RadixGatherPairPorts.requested rs)
   by (rewrite Packet,asked_packets;unfold rs;symmetry;apply slot_queries).
 assert(Homes:map (suffix(aw coord))(filter RadixLookup.ask(seq_of t))=map(digits(S h))(seq 0(length(filter RadixLookup.ask(seq_of t))))).
 { rewrite Packet,asked_packets,query_cursors,query_count;reflexivity. }
 destruct (@RadixLevelStep.rank_requests A (aw coord)(aw coord) f h (inspect coord)(suffix(aw coord))(field_value(aw coord)f)
   t rs o Sizes ltac:(lia) ltac:(lia) Q Homes)as [final [d [c [Run [Names [Width [K [Ht [Depth Work]]]]]]]]].
 exists final,d,c;split;[exact Run|];rewrite Count in K,Work.
 split;[|repeat split;assumption]. rewrite Names;etransitivity;[|apply (@named_level coord f (S h) data vs w old parents Old Dst Value Fits)].
 apply f_equal;unfold RadixLevelStep.items,ranked_input;apply f_equal2;[|reflexivity].
 apply f_equal;exact Packet.
Qed.
Print Assumptions physical_level.
