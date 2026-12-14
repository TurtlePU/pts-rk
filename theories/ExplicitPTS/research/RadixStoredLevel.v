From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixLevelGather RadixGatherNames
 RadixLevel RadixLevelNames RadixStoredRead SparseViewNames RadixPaddedGather.
From PTSrk.ExplicitPTS.research Require RadixReplyRows RadixRankBits RadixScatterNext RadixScatterNextInputs
 RadixGatherPairPorts RadixLevelStep RadixLevelDriver RadixScatterPairPorts RadixFixedLevel RadixSortedRead
 RadixCatalogCost RadixCatalog RadixOperands.
Import ListNotations.
Set Implicit Arguments.
Local Abbreviation bits_ := (list bool).
Local Abbreviation addr := RadixScatterNextInputs.key_field.
Local Abbreviation field_ := RadixScatterNextInputs.tag_field.
Local Abbreviation raw := RadixScatterNextInputs.raw.
Local Abbreviation parents := RadixScatterNextInputs.parents.
Local Abbreviation home := RadixScatterNextInputs.home_width.
Definition directory ts j coord:=match RadixScatterNextInputs.request_directory ts j coord with
 |Some q=>q|None=>Leaf ([],[]) end.
Definition batch ts j coord:=RadixLevelDriver.Batch (home ts j)
 (slots coord (S(home ts j)) (RadixCatalog.catalog_bank ts)(RadixCatalog.padded_atlas ts)(2^j) 0 (parents ts j))
 (directory ts j coord).
Lemma raw_numbered coord h ss:forall i,
 map(fun p:bits_*bits_=>true::fst p++snd p)(RadixScatterNextInputs.numbered_queries coord h i ss)=
 RadixLevelGather.queries coord h i ss.
Proof. induction ss;intro i;cbn;[reflexivity|f_equal;apply IHss]. Qed.
Lemma prepared ts j coord f:
 length(parents ts j)<=2^f ->
 RadixLevelDriver.good (aw coord) f (batch ts j coord) /\
 RadixPartition.leaves(directory ts j coord)=2*length(parents ts j) /\
 RadixPartition.height(directory ts j coord)<=S(home ts j).
Proof.
 intro Fit;destruct(RadixScatterNextInputs.directories ts j coord)as
 (Size & Cap & q & s & Q & Sd & Content & Cs & K & N & H & J & W & Targets & Homes).
 assert(D:directory ts j coord=q)by(unfold directory;now rewrite Q).
 split;[|rewrite D;auto]. unfold RadixLevelDriver.good,batch;cbn [RadixLevelDriver.home RadixLevelDriver.requests RadixLevelDriver.queries];rewrite D.
 rewrite slot_count;split;[split;[unfold parents,sites;cbn;lia|exact Cap]|];split;[exact Fit|].
 split.
 - apply Forall_forall;intros r M;apply (in_map (@snd (bits_*bits_) bits_)) in M;rewrite slot_sites in M.
   apply in_map_iff in M as [site_ [E _]];exact (eq_trans(f_equal (@length bool)(eq_sym E))(bits_length coord site_)).
 - split;[eapply Forall_impl;[|exact W];intros x F;exact(proj1 F)|]. split.
   + unfold RadixScatterNextInputs.raw_asks;rewrite RadixSortedRead.mapped_contents,Content,slot_queries.
     apply raw_numbered.
   + etransitivity;[exact Homes|];apply f_equal;apply f_equal;exact(eq_sym K).
Qed.
Lemma rank_fits f physical parents_ pair:
 Forall(fun r:RadixScatterPairPorts.record=>length(snd(fst(fst r)))=f /\ length(snd(snd(fst r)))=f)physical ->
 map semantic_pair physical=map pair parents_ ->RadixFixedLevel.fits f(input_rows parents_ pair).
Proof.
 intros W E;unfold RadixFixedLevel.fits,input_rows;rewrite Forall_map.
 apply Forall_forall;intros s I;pose proof (in_map pair _ _ I)as N;rewrite <-E in N.
 apply in_map_iff in N as [r [<- M]];destruct(proj1(Forall_forall _ _)W _ M)as [L R].
 unfold RadixCatalogCost.fits_pair,semantic_pair;cbn [fst snd];split;
 eapply Nat.lt_le_trans;[apply word_range|rewrite L;lia|apply word_range|rewrite R;lia].
Qed.
Theorem stored_pairs coord f h data_ vs w old ps t q:
 let a:=aw coord in let xs:=seq_of(raw t q) in
 RadixRankBits.result t=map(saved_name coord)old ->consistent old ->
 Forall(fun p:site*nat=>site_limit(fst p)<2^coord)old ->
 Forall(fun s=>site_limit s<2^coord)(destinations data_ vs w ps) ->
 RadixScatterNext.address_width t a->RadixRankBits.width t f ->
 Forall(fun p:bits_*bits_=>length(fst p)=a)(seq_of q)->
 RadixLevelStep.names f (RadixLevelStep.items a f(addr a)(field_ a)xs(slots coord h data_ vs w 0 ps))=
 map(saved_name coord)(label_level ps(successors data_ vs w old)).
Proof.
 intros a xs Names Uniform Old Dst Addr Width QW.
 set(mk:=RadixGatherPairPorts.make_record a f (addr a)(field_ a)xs).
 set(rs:=map mk(slots coord h data_ vs w 0 ps)).
 assert(Size:Forall(RadixReplyRows.size_ok a f (addr a)(field_ a))xs)
   by(exact (@RadixScatterNextInputs.raw_sizes a f t q Addr Width QW)).
 assert(Precision:Forall(fun r:RadixScatterPairPorts.record=>length(snd(fst(fst r)))=f /\ length(snd(snd(fst r)))=f)rs).
 { unfold rs;rewrite Forall_map;apply Forall_forall;intros [[l r] s] _;split;
   apply (@RadixGatherPairPorts.child_width a a f (addr a)(field_ a) xs _ Size). }
 assert(Pairs:forall ss i, Forall(fun s=>site_limit s<2^coord)(destinations data_ vs w ss)->
 map semantic_pair(map mk(slots coord h data_ vs w i ss))=map(successors data_ vs w old)ss).
 { induction ss as [|s ss IH];intros i Good;[reflexivity|].
   inversion Good as [|? ? L Tail];inversion Tail as [|? ? R Rest];subst.
   cbn [slots map];f_equal;[|apply IH;exact Rest].
   unfold mk,semantic_pair,RadixGatherPairPorts.make_record;cbn [fst snd];unfold successors,read.
   apply f_equal2;apply (@RadixStoredRead.child coord f old t q h);assumption. }
 specialize(Pairs ps 0 Dst);fold rs in Pairs.
 change (RadixLevelStep.names f rs=map(saved_name coord)(label_level ps(successors data_ vs w old))).
 apply ranking_agreement;[exact Precision|exact Pairs| |exact (@rank_fits f rs ps (successors data_ vs w old) Precision Pairs)].
 unfold rs;rewrite map_map;apply slot_sites.
Qed.
Theorem next ts j coord f t:
 let old:=old_catalog ts j in let q:=directory ts j coord in let a:=aw coord in
 RadixRankBits.result t=map(saved_name coord)old ->consistent old ->
 Forall(fun s=>site_limit s<2^coord)(map fst old++child_requests ts j) ->
 RadixScatterNext.address_width t a->RadixRankBits.width t f ->
 RadixLevelDriver.mathematical a f t(batch ts j coord)=map(saved_name coord)(old_catalog ts(S j)).
Proof.
 intros old q a Names Uniform Range Addr Width. apply Forall_app in Range as [Old Dst];rewrite Forall_map in Old.
 change (RadixLevelDriver.mathematical a f t(batch ts j coord)=map(saved_name coord)
   (step (RadixCatalog.catalog_bank ts)(RadixCatalog.padded_atlas ts)(2^j)old(parents ts j))).
 rewrite gathered_level_exact;apply stored_pairs;try assumption.
 destruct(RadixScatterNextInputs.directories ts j coord)as
 (_ & _ & qq & ss & Q & _ & _ & _ & _ & _ & _ & _ & W & _).
 change(Forall(fun p:bits_*bits_=>length(fst p)=aw coord)(seq_of(directory ts j coord))).
 unfold directory;rewrite Q;eapply Forall_impl;[|exact W];intros x H;exact(proj1 H).
Qed.
Lemma consistent_catalog ts j:consistent(old_catalog ts j).
Proof.
 destruct j as [|j];unfold old_catalog;cbn [gathered_levels].
 - intros s n I;cbn [build] in I|-*;apply in_map_iff in I as [z [E M]];injection E as <- <-;now apply read_mapped.
 - rewrite gathered_level_exact;apply labelled_consistent.
Qed.
Print Assumptions next.
