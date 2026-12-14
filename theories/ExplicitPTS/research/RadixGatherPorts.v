From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool Lia.
From PTSrk.ExplicitPTS Require Import NetALU NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixOrder RadixPorts
 RadixSortedRead RadixLookup RadixConnectedLookup RadixScatter RadixReplyTraversal RadixReplyMachine
 RadixReplyPorts RadixReplyCollect RadixReplyController RadixReplyValues RadixReplyRows.
Import ListNotations.
Set Universe Polymorphism.

Set Implicit Arguments.

Definition positive_sort s : positive (Sort s)=RadixPorts.positive s := eq_refl.
Definition rules_sort a b : table (Sort a)(Sort b)=option_map(place Sort)(RadixPorts.table a b). Proof. destruct a;reflexivity. Qed.
Lemma decoded_ports {A:Set} t : Forall clean (seq_of t) ->
 rename Sort (@RadixPorts.tree A t)=material(rawtree(decoded_tree t)).
Proof.
 induction t as [[k x]|l L r R];intro C.
 - inversion C as [|? ? [K Good] _];cbn [fst snd] in K,Good;subst k.
   destruct x as [|b bs];[discriminate|].
   change (@node symbol A (Sort RadixPorts.Single)[rename Sort(RadixPorts.bits []);rename Sort(RadixPorts.bits (b::bs))]=
     node(Sort RadixPorts.Single)[material(word []);material(word (b::bs))]);rewrite !word_sort;reflexivity.
 - apply Forall_app in C as [Cl Cr]. cbn [RadixPorts.tree fork_term rename map decoded_tree rawtree material].
   rewrite L,R by assumption;reflexivity.
Qed.
Definition proceed {A:Set} ps h (o:term symbol A):=node(Cmd Open)[node(Cmd Next)[material(commands ps);destination h o]].
Section Gather.
Variables (aw cw vw h:nat)(cmp home val:bytes->RadixReplyMachine.bits).
Definition private x:cursor bytes:=(RadixLookup.key aw x,RadixSortedRead.emit(encoded cmp home val x)).
Definition input (t:rope bytes):=Some(rmap private t).
Definition start {A:Set} t (o:term symbol A):graph@{Set Set Set Set} symbol A:=
 scatter_start Sort (S aw)(input t)(proceed (phases cw vw) h o).
Definition response xs q := read_payload vw cmp val q (predecessor aw xs (address aw q)).
Definition values xs:=map (response xs) (filter ask xs).

Lemma first_sort {A:Set} t (o:term symbol A):
 let kw:=S aw in let K:=leaves t in let G:=height t+kw in
 exists rt d w,
   RAMPortTrace.path positive table (start t o) d w (begin (phases cw vw) rt h o) /\
   seq_of rt=map (encoded cmp home val)(sorted aw(seq_of t)) /\
   leaves rt=K /\ height rt<=G /\ d<=1+kw*(3*G+4) /\ w<=1+kw*(5*K+3).
Proof.
 intros kw K G. set (o':=proceed (phases cw vw) h o).
 destruct (@scatter_run _ Sort positive table positive_sort rules_sort A kw(input t)o') as [d [w [Run [D W]]]].
 pose proof (iter_shape kw(input t)) as [L H].
 pose proof (private_sort_contents kw(input t)) as Result.
 fold (RadixScatter.returned kw(input t)) in L,H,Result.
 assert (Skips:forall x,skipn kw(RadixLookup.key aw x)=[]).
 { intro x;apply skipn_all2;unfold RadixLookup.key,kw;rewrite length_firstn;lia. }
 change (opt_contents(input t)) with (seq_of(rmap private t)) in Result.
 rewrite mapped_contents,(@sort_commutes _ _ private (RadixLookup.key aw) fst _ kw ltac:(intro;reflexivity)), map_map in Result.
 assert (C:opt_contents(RadixScatter.returned kw(input t))=map (fun x=>(@nil bool,RadixSortedRead.emit(encoded cmp home val x)))(sorted aw (seq_of t))).
 { rewrite Result;apply map_ext;intro x;unfold private,moving;cbn [fst snd];rewrite Skips;reflexivity. }
 clear Result. destruct (mapped_shape private t) as [Cnt Hei].
 change (opt_leaves(input t)) with (leaves(rmap private t)) in L,W.
 change (opt_height(input t)) with (height(rmap private t)) in H,D.
 rewrite Cnt in L,W;rewrite Hei in H,D.
 destruct(RadixScatter.returned kw(input t)) as [out|] eqn:Output;[|cbn in L;pose proof(positive_leaves t);lia].
 cbn [opt_contents] in C.
 assert (Good:Forall clean(seq_of out)).
 { rewrite C,Forall_map;apply Forall_forall;intros x _;split;[reflexivity|];cbn [snd];rewrite decode_emit;reflexivity. }
 exists(decoded_tree out),d,w;split.
 - unfold start;fold kw o'. unfold begin,RadixReplyPorts.drawing,draw,target,op,agent.
   cbn [kind stored map List.app];fold o'.
   unfold scatter_end in Run;change (RadixPorts.bucket(Some out)) with (@RadixPorts.tree A out) in Run.
   rewrite (decoded_ports out Good) in Run;exact Run.
 - destruct(decoded_shape out) as [Lc Hc]. cbn [opt_height opt_leaves] in H,L.
   split.
   + etransitivity;[apply decoded_contents|]. etransitivity;[apply f_equal;exact C|].
     rewrite map_map;apply map_ext;intro x;apply decode_emit.
   + split;[etransitivity;[exact Lc|exact L]|]. split;[eapply Nat.le_trans;[apply Nat.eq_le_incl;exact Hc|exact H]|]. split;[exact D|exact(proj2 W)].
Qed.

Lemma assign expected qs : forall n,
 map home qs=map (digits h)(seq n(length qs)) ->
 map (fun q=>(home q,expected q)) qs=addressed h n (map expected qs).
Proof. induction qs as [|q qs IH];intros n E;[reflexivity|].
 cbn [length seq map] in E;injection E as H T;cbn [map addressed];rewrite H,(IH (S n) T);reflexivity. Qed.

Theorem verified_gather {A:Set} t (o:term symbol A):
 let xs:=seq_of t in let qs:=filter ask xs in let kw:=S aw in let G:=height t+kw in let K:=leaves t in
 let p:=S cw+vw in
 Forall (size_ok cw vw cmp val) xs -> length qs<=2^h ->
 map home qs=map (digits h)(seq 0(length qs)) ->
 exists out d w, RAMPortTrace.path positive table (start t o) d w (scatter_end Sort(RadixScatter.stored out)o) /\
 opt_contents out=values xs /\ opt_height out<=G+h /\
 d<=1+kw*(3*G+4)+(6*G+9+p*(6*G+7))+(1+h*(3*(G+h)+4)) /\
 w<=1+kw*(5*K+3)+(12*K+p*(10*K)+3)+(1+h*(5*length qs+3)).
Proof.
 intros xs qs kw G K p Size Cap Homes.
 destruct(first_sort t o) as [rt [d [w [First [Order [Count [Height [D W]]]]]]]].
 fold kw G K xs in Order,Count,Height,D,W.
 set (ps:=phases cw vw). set (u:=final ps(initial rt)).
 destruct (@collected_answers aw cw vw cmp home val xs rt Order Size) as [Spent Correct];fold ps u in Spent,Correct.
 destruct (@controller A ps rt h 0 o Spent) as [dc [wc [Middle [Dc Wc]]]];fold u in Middle.
 assert (Arr:Permutation (opt_contents(collect u)) (addressed h 0 (values xs))).
 { pose proof (@assign (response xs) qs 0 Homes) as E. change (map (fun q=>(home q,response xs q)) qs=addressed h 0(values xs)) in E. rewrite <- E;exact Correct. }
 assert (Capacity:length(values xs)<=2^h) by (unfold values;rewrite length_map;exact Cap).
 destruct (@scatter_table _ Sort positive table positive_sort rules_sort A h (collect u)(values xs)o Capacity Arr)
   as [out [de [we [Last [Result [OH [De We]]]]]]].
 exists out,(d+(dc+de)),(w+(wc+we));split;[eapply link;[exact First|eapply link;[exact Middle|exact Last]]|].
 assert (H:opt_height(collect u)<=G).
 { eapply Nat.le_trans;[apply pruned_height|]. unfold u;rewrite (proj1(final_shape ps(initial rt))), (proj1(initial_shape rt));exact Height. }
 assert (P:length ps=p) by (unfold ps,phases,p;rewrite length_app,!repeat_length;reflexivity).
 rewrite P in Dc,Wc;rewrite Count in Wc. change (length(values xs)) with (length(map(response xs)qs)) in We.
 rewrite length_map in We. split;[exact Result|];split;[eapply Nat.le_trans;[exact OH|apply Nat.add_le_mono_r;exact H]|].
 split.
 - rewrite <-Nat.add_assoc. apply Nat.add_le_mono;[exact D|]. apply Nat.add_le_mono.
   + eapply Nat.le_trans;[exact Dc|]. rewrite Nat.add_0_r.
     apply Nat.add_le_mono;[apply Nat.add_le_mono_r,Nat.mul_le_mono_l,Height|].
     apply Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.mul_le_mono_l,Height.
   + eapply Nat.le_trans;[exact De|].
     apply Nat.add_le_mono_l,Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.mul_le_mono_l,Nat.add_le_mono_r,H.
 - rewrite <-Nat.add_assoc. apply Nat.add_le_mono;[exact W|]. apply Nat.add_le_mono;[|exact(proj2 We)].
   rewrite (Nat.mul_comm 12 K);exact Wc.
Qed.
End Gather.
Print Assumptions verified_gather.

Lemma clear_empty {A:Set} ps (o:term symbol A):
 RAMPortTrace.path positive table (equation(material(commands ps))(node(Cmd DropAcc)[o]))
   (S(length ps))(S(length ps))(part None o).
Proof. induction ps;[apply one,firing;reflexivity|]. cbn [length];eapply step with (v:=1);[apply firing;reflexivity|exact IHps]. Qed.
Lemma empty_program {A:Set} ps h (o:term symbol A):
 RAMPortTrace.path positive table (scatter_end Sort None (proceed ps h o))
 (4+length ps)(4+length ps)(scatter_start Sort h None o).
Proof.
 eapply step with (v:=1);[apply firing;reflexivity|]. eapply step with (v:=1);[apply firing;reflexivity|].
 replace (S(S(length ps))) with (S(length ps)+1) by lia.
 eapply link;[apply clear_empty|apply one,firing;reflexivity].
Qed.
Definition bank_start {A:Set} aw cw vw h cmp home val (t:option(rope bytes))(o:term symbol A):graph@{Set Set Set Set} symbol A:=
 scatter_start Sort (S aw)(option_map (rmap(private aw cmp home val))t)(proceed (phases cw vw) h o).
Lemma three_costs a b c x y z:a<=x->b<=y->c<=z->a+(b+c)<=x+y+z. Proof. lia. Qed.
Theorem verified_bank {A:Set} aw cw vw h cmp home val t (o:term symbol A):
 let xs:=opt_contents t in let qs:=filter ask xs in let kw:=S aw in let G:=opt_height t+kw in let K:=opt_leaves t in
 let p:=S cw+vw in Forall(size_ok cw vw cmp val)xs -> length qs<=2^h ->
 map home qs=map(digits h)(seq 0(length qs)) ->
 exists out d w,RAMPortTrace.path positive table (bank_start aw cw vw h cmp home val t o)d w(scatter_end Sort(RadixScatter.stored out)o) /\
 opt_contents out=values aw vw cmp val xs /\ opt_height out<=G+h /\
 d<=1+kw*(3*G+4)+(6*G+9+p*(6*G+7))+(1+h*(3*(G+h)+4)) /\
 w<=1+kw*(5*K+3)+(12*K+p*(10*K+1)+4)+(1+h*(5*length qs+3)).
Proof.
 destruct t as [t|];intros xs qs kw G K p Size Cap Homes.
 - destruct(@verified_gather aw cw vw h cmp home val A t o Size Cap Homes)
     as [out [d [w [Run [V [H [D W]]]]]]].
   exists out,d,w;split;[exact Run|];split;[exact V|];split;[exact H|];split;[exact D|].
   eapply Nat.le_trans;[exact W|]. apply Nat.add_le_mono_r,Nat.add_le_mono_l.
   change (12*K+p*(10*K)+3<=12*K+p*(10*K+1)+4).
   apply Nat.add_le_mono;[apply Nat.add_le_mono_l,Nat.mul_le_mono_l;lia|lia].
 - set (ps:=phases cw vw). set (o':=proceed ps h o).
   destruct (@scatter_run _ Sort positive table positive_sort rules_sort A kw None o') as [d [w [P [D W]]]].
   destruct (@scatter_run _ Sort positive table positive_sort rules_sort A h None o) as [e [v [Q [F V]]]].
   assert (Empty:forall n,RadixScatter.returned n None=None) by (induction n;[reflexivity|change(pass_map pop_bit (RadixScatter.returned n None)=None);now rewrite IHn]).
   rewrite Empty in P,Q. set (k:=4+length ps).
   exists None,(d+(k+e)),(w+(k+v));split.
   + eapply link;[exact P|eapply link;[apply empty_program|exact Q]].
   + split;[reflexivity|];split;[apply Nat.le_0_l|].
     assert (N:length ps=p) by (unfold ps,phases,p;rewrite length_app,!repeat_length;reflexivity).
     unfold k;rewrite N.
     cbn [opt_height opt_leaves] in D,W,F,V. change K with 0;change G with kw;change (length qs) with 0.
     split.
     * apply three_costs;[exact D| |].
       -- clear -p kw;nia.
       -- eapply Nat.le_trans;[exact F|]. apply Nat.add_le_mono_l,Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.mul_le_mono_l;lia.
     * apply three_costs;[exact(proj2 W)|lia|exact(proj2 V)].
Qed.
Print Assumptions verified_bank.
