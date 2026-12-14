From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixOrder RadixPorts
 RadixSortedRead RadixLookup RadixScatter RadixScatterPair RadixReplyTraversal RadixOpenPorts
 RadixReplyMachine RadixReplyPorts RadixReplyCollect RadixReplyController RadixReplyValues RadixReplyRows RadixGatherPorts.
From PTSrk.ExplicitPTS.research Require RadixScatterPairPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Abbreviation Psort:=RadixScatterPairPorts.Sort.
Local Abbreviation Pcmd:=RadixScatterPairPorts.Cmd.
Local Abbreviation dir:=RadixScatterPairPorts.directory.
Local Abbreviation pdraw:=RadixScatterPairPorts.drawing.
Local Abbreviation ptab:=RadixScatterPairPorts.table.
Local Abbreviation ppos:=RadixScatterPairPorts.positive.
Local Abbreviation pval:=RadixScatterPairPorts.values.
Local Abbreviation pout:=RadixScatterPairPorts.output.
Local Abbreviation sites:=RadixScatterPairPorts.sites.
Local Abbreviation layout:=RadixScatterPairPorts.layout.
Local Abbreviation assemble:=RadixScatterPairPorts.assemble.
Local Abbreviation indexed:=RadixScatterPairPorts.indexed.
Local Abbreviation rec:=RadixScatterPairPorts.record.
Local Abbreviation pair_data:=RadixScatterPairPorts.pair_data.

Lemma pair_polar s:positive(pair_symbol s)=ppos s.
Proof. destruct s;reflexivity. Qed.
Lemma pair_rules a b : table(pair_symbol a)(pair_symbol b)=option_map(place pair_symbol)(ptab a b).
Proof. destruct a as [a|a], b as [b|b];destruct a,b;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma twice {A:Set} (x:term RadixPorts.symbol A):rename pair_symbol(rename Psort x)=rename Sort x.
Proof. revert x;fix IH 1;intros [i|s ws];[reflexivity|]. cbn [rename];rewrite map_map;f_equal;induction ws;cbn [map];[reflexivity|f_equal;auto]. Qed.
Definition copied {A:Set} (x:literal RadixScatterPairPorts.symbol):term symbol A:=material(RadixOpenPorts.lit pair_symbol x).
Lemma copied_eq {A:Set} x: @copied A x=rename pair_symbol(material x). Proof. symmetry;apply lit_term. Qed.
Definition saved {A:Set} h f(sites_:list bytes)(o:term symbol A):term symbol A:=
 match indexed h sites_ with
 |Some d=>node(Pair RadixScatterPairPorts.Begin)[copied(dir d);
     node(Pair RadixScatterPairPorts.ToRank)[rename Sort(RadixPorts.counter(2*f));o]]
 |None=>o end.
Definition pair_start {A:Set} f (t:layout) (o:term symbol A):=
 equation(rename Sort(RadixPorts.tree(expand(pval t))))
   (node(Pair RadixScatterPairPorts.Begin)[copied(dir(sites t));
   node(Pair RadixScatterPairPorts.ToRank)[rename Sort(RadixPorts.counter(2*f));o]]).
Lemma pair_trace {A:Set} f (t:layout) (o:term symbol A):RadixScatterPairPorts.fixed f t ->
 exists d w, RAMPortTrace.path positive table (pair_start f t o)d w
 (scatter_start Sort (2*f)(Some(pout t))o) /\ d<=4*height(pval t)+13+4*f /\ w+3<=(16+4*f)*leaves(pval t).
Proof.
 intro Uniform;destruct(RadixScatterPairPorts.execute Uniform)as [d [w [Go [D W]]]].
 set (cont:=node(Pair RadixScatterPairPorts.ToRank)[rename Sort(RadixPorts.counter(2*f));o]).
 pose proof (@installed _ _ pair_symbol ppos positive ptab table pair_polar pair_rules
 _ _ _ RadixScatterPairPorts.look RadixScatterPairPorts.op RadixScatterPairPorts.response
 RadixScatterPairPorts.first RadixScatterPairPorts.second RadixScatterPairPorts.act RadixScatterPairPorts.join
 (@RadixScatterPairPorts.entered) ltac:(intros ? [] x;reflexivity) ltac:(intros ? [] l r;reflexivity)
 A _ _ _ _ cont Go) as T.
 change (RAMPortTrace.path positive table (equation(copied(RadixScatterPairPorts.rows t))
 (node(Pair RadixScatterPairPorts.Begin)[copied(dir(sites t));cont]))d w
 (equation(node(Pair RadixScatterPairPorts.Done)[copied(RadixScatterPairPorts.packed(pout t))])cont)) in T.
 rewrite(@copied_eq A (RadixScatterPairPorts.rows t)),RadixScatterPairPorts.bank_sort,twice in T.
 rewrite(@copied_eq A (RadixScatterPairPorts.packed(pout t))),RadixScatterPairPorts.packed_sort,twice in T.
 exists(d+1),(w+1);split;[|lia]. eapply RAMPortTrace.link;[exact T|]. apply one,firing;reflexivity.
Qed.

Theorem finish_home {A:Set} h f input (rs:list rec)(o:term symbol A):
 0<length rs<=2^h -> Forall(RadixScatterPairPorts.width_ok f)rs ->
 Permutation (opt_contents input) (RadixScatter.addressed(S h)0(children(map pair_data rs))) ->
 exists u d w,indexed h rs=Some u /\
 RAMPortTrace.path positive table
   (RadixScatter.scatter_start Sort(S h)input (saved h f (map snd rs)o)) d w
   (RadixScatter.scatter_start Sort(2*f)(Some(pout(assemble u)))o) /\
 d<=1+S h*(3*(opt_height input+S h)+4)+4*h+13+4*f /\
 w<=1+S h*(10*length rs+3)+(16+4*f)*length rs.
Proof.
 intros Cap Width P. set (vs:=map pair_data rs).
 assert (N:length vs=length rs) by (unfold vs;apply length_map).
 assert (K:length vs<=2^h) by lia.
 pose proof (@consecutive_siblings h input vs K P)as Shape. unfold vs in Shape;rewrite RadixScatterPairPorts.parent_rows in Shape.
 pose proof (RadixSortedRead.iter_shape (S h)input) as [Count Hgt];fold(RadixScatter.returned(S h)input)in Count.
 pose proof (@RadixScatter.addressed_count (S h)input (children vs) P) as Size;rewrite RadixScatterPairPorts.child_length in Size;unfold vs in Size;rewrite length_map in Size.
 pose proof(@RadixScatterPairPorts.trie_bound rec h (RadixScatterPairPorts.locate h 0 rs) [])as H;fold(indexed h rs)in H.
 assert (Good:Forall(RadixScatterPairPorts.width_ok f)(opt_contents(indexed h rs))).
 { apply RadixScatterPairPorts.trie_valid;intros k x X;apply (proj1(Forall_forall _ _) Width);eapply RadixScatterPairPorts.locate_in;exact X. }
 pose proof (@RadixScatterPairPorts.indexed_map _ _ h (@snd (RadixScatterPairPorts.child*RadixScatterPairPorts.child)bytes) rs)as Site.
 destruct(indexed h rs)as [u|]eqn:U.
 2:{ rewrite Shape in Count;cbn in Count;exfalso;pose proof(eq_trans Count Size) as Impossible;lia. }
 pose proof (eq_trans Site (f_equal (option_map(RadixSortedRead.rmap (@snd (RadixScatterPairPorts.child*RadixScatterPairPorts.child)bytes))) U)) as Site1;clear Site;rename Site1 into Site. cbn [option_map] in Shape,Site;cbn [opt_height] in H. cbn [opt_contents] in Good.
 destruct(RadixScatterPairPorts.source_shape u)as [V Sites]. rewrite <-V in Shape;pose proof (eq_trans Site (f_equal (@Some (rope bytes)) (eq_sym Sites))) as Site1; clear Site;rename Site1 into Site.
 pose proof (@RadixScatter.scatter_run symbol Sort positive table positive_sort rules_sort
     A (S h) input (saved h f (map snd rs)o)) as [a [b [Run [D W]]]].
 rewrite Shape in Run;unfold RadixScatter.scatter_end,RadixPorts.bucket,RadixPorts.root in Run;
   cbn [option_map RadixPorts.get_tree] in Run.
 assert (Fields:RadixScatterPairPorts.fixed f(assemble u)).
 { unfold RadixScatterPairPorts.fixed;rewrite V,RadixSortedRead.mapped_contents,Forall_map.
   apply Forall_forall;intros [[x y]s] M;pose proof(proj1(Forall_forall _ _)Good _ M)as [L R].
   unfold pair_data,RadixScatterPairPorts.data;cbn [fst snd length] in *;lia. }
 destruct(@pair_trace A f(assemble u)o Fields)as [e [v [Finish [E F]]]].
 unfold pair_start in Finish.
 assert (Conn:saved h f(map snd rs)o=node(Pair RadixScatterPairPorts.Begin)[copied(dir(sites(assemble u)));node(Pair RadixScatterPairPorts.ToRank)[rename Sort(RadixPorts.counter(2*f));o]]).
 { unfold saved;now rewrite Site. }

 assert (Done:RAMPortTrace.path positive table
    (RadixScatter.scatter_start Sort(S h)input(saved h f(map snd rs)o))(a+e)(b+v)
    (RadixScatter.scatter_start Sort(2*f)(Some(pout(assemble u)))o)).
 { eapply RAMPortTrace.link;[exact Run|];rewrite Conn;exact Finish. }
 assert(He:height(pval(assemble u))=height u)by(rewrite V;apply RadixSortedRead.mapped_shape).
 assert(Kc:leaves(pval(assemble u))=length rs).
 { rewrite Shape in Count;cbn [opt_leaves] in Count. pose proof (RadixScatterPairPorts.counted(assemble u))as T;rewrite seq_length in T;pose proof(eq_trans(eq_sym T)(eq_trans Count Size));lia. }
 exists u,(a+e),(b+v);split;[reflexivity|];split;[exact Done|].
 rewrite He in E;rewrite Kc in F;rewrite Size in W;split;nia.
Qed.

Lemma prefix {A:Set} aw cw vw h cmp home val t (o:term symbol A):
 let xs:=seq_of t in let kw:=S aw in let G:=height t+kw in let K:=leaves t in let p:=S cw+vw in
 Forall (size_ok cw vw cmp val) xs ->
 map home(filter ask xs)=map(digits h)(seq 0(length(filter ask xs))) ->
 exists out d w,RAMPortTrace.path positive table(start aw cw vw h cmp home val t o)d w (scatter_start Sort h out o) /\
 Permutation(opt_contents out)(addressed h 0(RadixGatherPorts.values aw vw cmp val xs)) /\ opt_height out<=G /\
 d<=1+kw*(3*G+4)+(6*G+9+p*(6*G+7)) /\ w<=1+kw*(5*K+3)+(12*K+p*(10*K)+3).
Proof.
 intros xs kw G K p Size Homes.
 destruct(@first_sort aw cw vw h cmp home val A t o) as [rt [d [w [First [Order [Count [Height [D W]]]]]]]].
 fold kw G K xs in Order,Count,Height,D,W. set (ps:=phases cw vw). set (u:=final ps(initial rt)).
 destruct (@collected_answers aw cw vw cmp home val xs rt Order Size) as [Spent Correct];fold ps u in Spent,Correct.
 destruct (@controller A ps rt h 0 o Spent) as [dc [wc [Middle [Dc Wc]]]];fold u in Middle.
 exists(collect u),(d+dc),(w+wc);split;[eapply link;[exact First|exact Middle]|]. split.
 - pose proof (@assign h home (response aw vw cmp val xs)(filter ask xs) 0 Homes) as E.
   change (map(fun q=>(home q,response aw vw cmp val xs q))(filter ask xs)=addressed h 0 (RadixGatherPorts.values aw vw cmp val xs)) in E.
   rewrite <-E;exact Correct.
 - split.
   + eapply Nat.le_trans;[apply pruned_height|]. unfold u;rewrite(proj1(final_shape ps(initial rt))),(proj1(initial_shape rt));exact Height.
   + assert (P:length ps=p) by (unfold ps,phases,p;rewrite length_app,!repeat_length;reflexivity).
     rewrite P in Dc,Wc;rewrite Count in Wc. split;apply Nat.add_le_mono;try assumption.
     * eapply Nat.le_trans;[exact Dc|];rewrite Nat.add_0_r.
       apply Nat.add_le_mono;[apply Nat.add_le_mono_r,Nat.mul_le_mono_l,Height|].
       apply Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.mul_le_mono_l,Height.
     * rewrite(Nat.mul_comm 12 K);exact Wc.
Qed.

Definition child_response aw vw cmp val xs q:RadixScatterPairPorts.child:=
 let bs:=response aw vw cmp val xs q in (hd false bs,tl bs).
Definition requests:=(bytes*bytes*bytes)%type.
Definition requested (rs:list requests):=RadixScatterPair.children(map (@fst (bytes*bytes) bytes) rs).
Definition make_record aw vw cmp val xs(r:requests):rec:=
 ((child_response aw vw cmp val xs (fst(fst r)),child_response aw vw cmp val xs (snd(fst r))),snd r).
Lemma child_payload aw vw cmp val xs q:
 RadixScatterPairPorts.data(child_response aw vw cmp val xs q)=response aw vw cmp val xs q.
Proof. unfold RadixScatterPairPorts.data,child_response,response,read_payload;destruct(predecessor _ _ _);reflexivity. Qed.
Lemma children_records aw vw cmp val xs rs:children(map pair_data (map(make_record aw vw cmp val xs)rs))=
 map(response aw vw cmp val xs)(requested rs).
Proof. induction rs as [|[[l r] s] rs IH];[reflexivity|].
 cbn [map requested children make_record pair_data fst snd] in *;rewrite !child_payload,IH;reflexivity. Qed.
Lemma child_width aw cw vw cmp val xs q: Forall(size_ok cw vw cmp val)xs ->
 length(snd(child_response aw vw cmp val xs q))=vw.
Proof. intro Sizes;unfold child_response,response,read_payload;destruct(predecessor aw xs(address aw q)) as [x|]eqn:E;[|apply repeat_length].
 cbn [payload snd tl];destruct(same_bits _ _);[|apply repeat_length].
 unfold predecessor in E;apply last_member,filter_In in E as [I K]. apply Nat.eqb_eq,same_key in K as [Q _].
 apply (proj2(proj1(Forall_forall _ _) Sizes x I)),Q.
Qed.
Theorem verified_gather_pair {A:Set} aw cw f h cmp home val t (rs:list requests)(o:term symbol A):
 let xs:=seq_of t in let kw:=S aw in let G:=height t+kw in let K:=leaves t in let p:=S cw+f in
 let outcomes:=map(make_record aw f cmp val xs)rs in
 Forall(size_ok cw f cmp val)xs -> 0<length rs<=2^h -> filter ask xs=requested rs ->
 map home(filter ask xs)=map(digits(S h))(seq 0(length(filter ask xs))) ->
 exists u d w,indexed h outcomes=Some u /\
 RAMPortTrace.path positive table(start aw cw f (S h) cmp home val t (saved h f(map snd rs)o)) d w
 (scatter_start Sort(2*f)(Some(pout(assemble u)))o) /\
 d<=1+kw*(3*G+4)+(6*G+9+p*(6*G+7))+(1+S h*(3*(G+S h)+4)+4*h+13+4*f) /\
 w<=1+kw*(5*K+3)+(12*K+p*(10*K)+3)+(1+S h*(10*length rs+3)+(16+4*f)*length rs).
Proof.
 intros xs kw G K p outcomes Sizes Cap Qs Homes.
 assert (Len:length outcomes=length rs) by (unfold outcomes;apply length_map).
 assert (Sites:map snd outcomes=map snd rs) by (unfold outcomes;rewrite map_map;apply map_ext;reflexivity).
 assert (Correct:children(map pair_data outcomes)=RadixGatherPorts.values aw f cmp val xs)
   by(unfold outcomes,RadixGatherPorts.values;rewrite children_records,Qs;reflexivity).
 assert (Widths:Forall(RadixScatterPairPorts.width_ok f)outcomes).
 { unfold outcomes;rewrite Forall_map;apply Forall_forall;intros [[l r]s] _;split;
    apply (@child_width aw cw f cmp val xs);exact Sizes. }
 set (cont:=saved h f(map snd rs)o).
 destruct(@prefix A aw cw f (S h) cmp home val t cont Sizes Homes)as [outs [a [b [P [Perm [H [D W]]]]]]].
 fold kw G K p in H,D,W. fold xs in Perm;rewrite <-Correct in Perm.
 destruct(@finish_home A h f outs outcomes o ltac:(lia) Widths Perm)as [u [i [j [E [Run [Time Work]]]]]].
 rewrite Sites in Run;fold cont in Run;exists u,(a+i),(b+j);split;[exact E|];split;[eapply link;eassumption|].
 rewrite Len in Work. split;apply Nat.add_le_mono;try assumption.
 eapply Nat.le_trans;[exact Time|].
 apply Nat.add_le_mono_r,Nat.add_le_mono_r,Nat.add_le_mono_r,Nat.add_le_mono_l,Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.mul_le_mono_l,Nat.add_le_mono_r,H.
Qed.
Print Assumptions verified_gather_pair.
