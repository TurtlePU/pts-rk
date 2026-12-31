From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOrder RadixLevel RadixDenseRows.
From PTSrk.ExplicitPTS.research Require RadixReplyRows RadixLookup RadixRankBits RadixRankPorts RadixGatherPairPorts RadixGatherPairHost RadixLevelHost RadixLevelRank RadixDirectoryOrder RadixSortedRead RadixScatterPairPorts RadixScatterNext RadixScatterNextHost RadixOpenPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation sym:=RadixLevelHost.symbol.
Local Abbreviation rules:=RadixLevelHost.table.
Local Abbreviation pos:=RadixLevelHost.positive.
Local Abbreviation rec:=RadixScatterPairPorts.record.
Local Abbreviation req:=RadixGatherPairPorts.requests.
Definition pair_key (e:rec):=snd(snd(fst e))++snd(fst(fst e)).
Definition site (e:rec):=snd e.
Lemma rank_ready u:RadixScatterPairPorts.output(RadixScatterPairPorts.assemble u)=
 RadixSortedRead.rmap (coded pair_key site) u.
Proof. induction u as [[[[a x][b y]]s]|l L r R];cbn;[reflexivity|now rewrite L,R]. Qed.
Definition items aw f cmp val xs (rs:list req):=map(RadixGatherPairPorts.make_record aw f cmp val xs)rs.
Definition names f (xs:list rec):=map(strip site)(label_rows(value pair_key)(sorted_values pair_key (2*f) xs)0).
Definition address_start {A:Set} aw cw f h cmp home val t (rs:list req) (o:term sym A):=
 RadixGatherPairHost.start RadixLevelHost.gather aw cw f (S h) cmp home val t
  (RadixGatherPairHost.saved RadixLevelHost.gather h f(map snd rs)(RadixLevelRank.marker (2*f) f o)).
Definition gather_rounds aw cw f h ht :=
 let kw:=S aw in let G:=ht+kw in let p:=S cw+f in
  1+kw*(3*G+4)+(6*G+9+p*(6*G+7))+(1+S h*(3*(G+S h)+4)+4*h+13+4*f).
Definition gather_work aw cw f h k n :=
 let kw:=S aw in let p:=S cw+f in
  1+kw*(5*k+3)+(12*k+p*(10*k)+3)+(1+S h*(10*n+3)+(16+4*f)*n).
Definition rounds aw cw f h ht:=gather_rounds aw cw f h ht+ (6+(2*f+f+1)*(10*(h+2*f)+13)).
Definition work aw cw f h k n:=gather_work aw cw f h k n+(6+(2*f+f)*(16*n+4)).
Lemma keys_fit aw cw f cmp val xs rs : Forall(RadixReplyRows.size_ok cw f cmp val)xs ->
 Forall(fun x=>length(pair_key x)=2*f)(items aw f cmp val xs rs).
Proof.
 intro Fit;unfold items;rewrite Forall_map;apply Forall_forall;intros [[l r] s] _.
 unfold pair_key,RadixGatherPairPorts.make_record;cbn [fst snd];rewrite length_app,!(@RadixGatherPairPorts.child_width aw cw f cmp val xs _ Fit);lia.
Qed.
Theorem rank_requests {A:Set} aw cw f h cmp home val t (rs:list req)(o:term sym A):
 let xs:=seq_of t in let outcomes:=items aw f cmp val xs rs in
 Forall (RadixReplyRows.size_ok cw f cmp val)xs -> 0<length rs<=2^h -> length rs<=2^f ->
 filter RadixLookup.ask xs=RadixGatherPairPorts.requested rs ->
 map home(filter RadixLookup.ask xs)=map(digits(S h))(seq 0(length(filter RadixLookup.ask xs))) ->
 exists final d c,RAMPortTrace.path pos rules (address_start aw cw f h cmp home val t rs o) d c (RadixLevelRank.ranked final o) /\
 RadixRankBits.result final=names f outcomes /\ RadixRankBits.width final f /\
 RadixRankPorts.leaves final=length rs /\ RadixRankPorts.height final<=h+2*f /\
 d<=rounds aw cw f h (height t) /\ c<=work aw cw f h (leaves t) (length rs).
Proof.
 intros xs outcomes Sizes Cap Fit Qs Homes.
 destruct (@RadixGatherPairHost.verified_gather_pair sym RadixLevelHost.gather pos rules
  RadixLevelHost.gather_positive RadixLevelHost.gather_table A aw cw f h cmp home val t rs (RadixLevelRank.marker (2*f) f o)
   Sizes Cap Qs Homes) as [u [d [v [Dir [Go [D V]]]]]].
 fold xs outcomes in Dir;fold (gather_rounds aw cw f h (height t)) in D;fold (gather_work aw cw f h (leaves t)(length rs)) in V.
 assert (Len:length outcomes=length rs) by (unfold outcomes,items;apply length_map).
 destruct(@RadixDirectoryOrder.indexed_order _ h outcomes ltac:(lia))as [Order Ht].
 change (RadixScatterPairPorts.indexed h outcomes=Some u) in Dir;rewrite Dir in Order,Ht;cbn [opt_contents opt_height] in Order,Ht.
 assert (K:leaves u=length rs) by (rewrite <-seq_length,Order;exact Len).
 assert (Keys:Forall(fun x=>length(pair_key x)=2*f)(seq_of u)) by (rewrite Order;eapply keys_fit;exact Sizes).
 destruct (@RadixLevelRank.verified_rank rec pair_key site A (2*f) f u o Keys ltac:(lia)) as [final [e [z [Rank [Result [Width [Count [Height [Span Cost]]]]]]]]].
 exists final,(d+e),(v+z);split.
 - unfold address_start;eapply RAMPortTrace.link;[exact Go|]. rewrite rank_ready;exact Rank.
 - unfold names;rewrite <-Order;split;[exact Result|];split;[exact Width|];split;[lia|];split;[lia|].
   unfold rounds,work;split;apply Nat.add_le_mono;try assumption.
   + eapply Nat.le_trans;[exact Span|];apply Nat.add_le_mono_l,Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.mul_le_mono_l,Nat.add_le_mono_r,Ht.
   + now rewrite K in Cost.
Qed.
Print Assumptions rank_requests.

Lemma name_sites f xs: map fst (names f xs)=map site (sorted_values pair_key (2*f) xs).
Proof.
 unfold names;rewrite map_map;rewrite <-(labels_payload (value pair_key) (sorted_values pair_key(2*f)xs) 0) at 2.
 rewrite map_map;reflexivity.
Qed.
Lemma payload_width t b:Forall(fun x=>length x=b)(map fst(RadixRankBits.result t))->RadixScatterNext.address_width t b.
Proof.
 induction t as [q bs x|c v a l L r R'];intro Sizes.
 - inversion Sizes;assumption.
 - cbn [RadixRankBits.result] in Sizes;rewrite map_app,Forall_app in Sizes;cbn [RadixScatterNext.address_width];intuition.
Qed.
Lemma site_width aw vw cmp val xs rs b:Forall(fun r:req=>length(snd r)=b)rs ->
 Forall(fun s=>length s=b)(map fst(names vw(items aw vw cmp val xs rs))).
Proof.
 intro Sizes;rewrite name_sites,Forall_map.
 eapply Permutation_Forall;[apply sorted_permutation|].
 unfold items;rewrite Forall_map;exact Sizes.
Qed.

(** The collector takes its rank words from the scan above.  It retains
    one archive wire and sends the other bank directly to the sort that
    will serve the following level. *)
Theorem advance {A:Set} aw cw f h cmp home val t (rs:list req) aw' qs (archive next:term sym A):
 let xs:=seq_of t in let outcomes:=items aw f cmp val xs rs in
 Forall (RadixReplyRows.size_ok cw f cmp val)xs -> 0<length rs<=2^h -> length rs<=2^f ->
 filter RadixLookup.ask xs=RadixGatherPairPorts.requested rs ->
 map home(filter RadixLookup.ask xs)=map(digits(S h))(seq 0(length(filter RadixLookup.ask xs))) ->
 Forall(fun r:req=>length(snd r)=aw')rs -> Forall(fun q:list bool*list bool=>length(fst q)=aw')(seq_of qs) ->
 exists final d c,RAMPortTrace.path pos rules
 (address_start aw cw f h cmp home val t rs (RadixScatterNextHost.continuation aw' qs archive next))
 d c (RadixScatterNextHost.delivered aw' final qs archive next) /\
 RadixRankBits.result final=names f outcomes /\
 d<=rounds aw cw f h (height t)+(3*Nat.max(h+2*f)(height qs)+2*f+2*aw'+9) /\
 c<=work aw cw f h (leaves t) (length rs)+((2*f+2*aw'+8)*length rs+(2*aw'+6)*leaves qs).
Proof.
 intros xs outcomes Sizes Cap Fit Qs Homes Sites NextSize.
 destruct (@rank_requests A aw cw f h cmp home val t rs (RadixScatterNextHost.continuation aw' qs archive next)
  Sizes Cap Fit Qs Homes)as [final [d [v [Go [Names [Width [K [Ht [D W]]]]]]]]];fold xs outcomes in Names.
 assert (Site:RadixScatterNext.address_width final aw').
 { apply payload_width;rewrite Names;apply site_width,Sites. }
 destruct (@RadixScatterNextHost.dispatch A aw' f final qs archive next Site Width NextSize)
   as [e [z [Collect [E Z]]]].
 exists final,(d+e),(v+z);split.
 - eapply RAMPortTrace.link;[exact Go|]. rewrite RadixScatterNextHost.on_rank,RadixOpenPorts.lit_term in Collect;exact Collect.
 - split;[exact Names|];split;apply Nat.add_le_mono;try assumption.
   + eapply Nat.le_trans;[exact E|];apply Nat.add_le_mono_r,Nat.add_le_mono_r,Nat.add_le_mono_r,Nat.mul_le_mono_l,Nat.max_le_compat_r,Ht.
   + eapply Nat.le_trans;[exact Z|];apply Nat.add_le_mono_r,Nat.mul_le_mono_l,Nat.eq_le_incl;exact K.
Qed.
Print Assumptions advance.
