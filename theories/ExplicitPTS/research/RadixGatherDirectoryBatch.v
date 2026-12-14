From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixSortedRead RadixPorts RadixRankBits RadixRankPorts
 RadixScatterPair RadixScatterPairPorts RadixGatherPairPorts RadixScatterNextInputs RadixGatherDirectory RadixDirectoryOrder
 RadixLevelDriver RadixOccurrenceGroups.
Import ListNotations.
Set Implicit Arguments.

Definition qrows h '(x,i):list(bytes*bytes):=
 [(left_addr x,false::digits h i);(right_addr x,true::digits h i)].
Definition req h '(x,i):RadixGatherPairPorts.requests:=
 ((true::left_addr x++false::digits h i,true::right_addr x++true::digits h i),parent x).
Definition entries h (t:rope descriptor):=map (req h)(combine(seq_of t)(seq 0(length(seq_of t)))).
Definition batch h t:=Batch h(entries h t)(fst(built(addresses h t))).
Lemma seq_dirs h t:RadixRankBits.width t h ->
 seq_of(fst(built t))=flat_map(qrows h)(RadixRankBits.result t).
Proof. induction t as [b bs x|c o a l L r R];intro W.
 - cbn [built two fst seq_of qrows RadixRankBits.result flat_map List.app];assert(E:digits h(number(rev bs))=rev bs).
   { apply binary_injective;[rewrite digits_length,length_rev;exact(eq_sym W)|apply digits_number;rewrite <-W;apply bounded_digits]. }
   rewrite E;reflexivity.
 - destruct W as [W Z];cbn [built dir_join fst seq_of RadixRankBits.result];rewrite flat_map_app,L,R by assumption;reflexivity.
Qed.
Lemma site_dir t:snd(built t)=rmap parent(original t).
Proof. induction t;[reflexivity|cbn [built dir_join original snd rmap];now rewrite IHt1,IHt2]. Qed.
Lemma entries_sites h (xs:list descriptor):forall i,
 map snd(map(req h)(combine xs(seq i(length xs))))=map parent xs.
Proof. induction xs;intro;[reflexivity|cbn;f_equal;apply IHxs]. Qed.
Lemma entries_count h t:length(entries h t)=length(seq_of t).
Proof. unfold entries;rewrite length_map,length_combine,length_seq,Nat.min_id;reflexivity. Qed.
Lemma queries_homes h xs:forall i,map snd(flat_map(qrows h)(combine xs(seq i(length xs))))=
 map(digits(S h))(seq(2*i)(2*length xs)).
Proof.
 induction xs;intro i;[reflexivity|]. cbn [length seq combine qrows flat_map List.app map].
 replace (2*S(length xs)) with (S(S(2*length xs))) by lia;cbn [seq map].
 destruct(double_keys h i)as [L R];rewrite L,R,IHxs;f_equal;f_equal;f_equal;f_equal;lia.
Qed.
Lemma queries_count h n:length(flat_map(qrows h)n)=2*length n.
Proof. induction n as [|[p k] ns IH];cbn;lia. Qed.
Lemma raw_targets h ns:map(fun p:bytes*bytes=>true::fst p++snd p)(flat_map(qrows h)ns)=
 requested(map(req h)ns).
Proof. induction ns as [|[p k]ns IH];[reflexivity|cbn [requested qrows req map flat_map children List.app fst snd] in *;rewrite IH;reflexivity]. Qed.
Theorem ready aw f h t:length(seq_of t)<=2^h ->length(seq_of t)<=2^f ->
 Forall(fixed aw)(seq_of t)->RadixLevelDriver.good aw f(batch h t).
Proof.
 intros C F Sizes;unfold RadixLevelDriver.good,batch;cbn [home queries requests].
 pose proof (@seq_dirs h (addresses h t)(addressed_width _ _)) as Q;rewrite numbered_payloads in Q by exact C.
 rewrite entries_count;split;[split;[pose proof(nonempty t);destruct(seq_of t);[contradiction|cbn;lia]|exact C]|].
 split;[exact F|];split.
 - change (Forall(fun x:RadixGatherPairPorts.requests=>(fun s:bytes=>length s=aw)(snd x))(entries h t)). rewrite <-Forall_map;unfold entries;rewrite entries_sites,Forall_map.
   apply Forall_forall;intros x I;exact(proj1(proj1(Forall_forall _ _)Sizes x I)).
 - split.
   + change (Forall(fun q:bytes*bytes=>length(fst q)=aw)(seq_of(fst(built(addresses h t))))). rewrite Q;clear -Sizes. generalize 0;induction Sizes;intros i;cbn [length seq combine flat_map qrows List.app];constructor;[|constructor];try apply IHSizes;apply H.
   + split.
     * unfold raw_asks,entries;rewrite mapped_contents,Q,raw_targets;reflexivity.
     * change(map snd(seq_of(fst(built(addresses h t))))=map(digits(S h))(seq 0 (RadixPartition.leaves(fst(built(addresses h t))))));rewrite <-RadixPartition.seq_length,Q,queries_count,length_combine,length_seq,Nat.min_id;apply(queries_homes h (seq_of t) 0).
Qed.
Theorem aligned_sites h t:Some t=pack_rows h(seq_of t)->length(seq_of t)<=2^h->
 indexed h(map snd(entries h t))=Some(snd(built(addresses h t))).
Proof.
 intros E C;unfold entries;rewrite entries_sites,indexed_map,indexed_packing by exact C.
 rewrite <-E,site_dir,(proj1(numbered_shape h t));reflexivity.
Qed.
Print Assumptions ready.
Print Assumptions aligned_sites.
