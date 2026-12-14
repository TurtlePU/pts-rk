From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted Bool Lia.
From PTSrk.ExplicitPTS.research Require Import RadixPorts RadixInteraction RadixPartition RadixOrder RadixLookup RadixWordScan RadixConnectedLookup
  RadixReplyMachine RadixReplyController RadixReplyCollect RadixReplyValues.
Import ListNotations.
Set Implicit Arguments.

Section Data.
Variables (aw cw vw:nat) (cmp home val:bytes->bits).
Definition donor (src:option bytes) := option_map (fun x=>false::cmp x++rev(val x)) src.
Definition encoded (x:bytes):raw := if ask x then ask_raw(cmp x)(home x) else write_raw(cmp x)(val x).
Definition size_ok (x:bytes):=length(cmp x)=cw /\ (ask x=false -> length(val x)=vw).
Definition source_ok (src:option bytes):=match src with
 |None=>True|Some x=>length(cmp x)=cw /\ length(val x)=vw end.
Definition read_payload q (src:option bytes):=match src with
 |Some x=>payload vw (same_bits (cmp q)(cmp x))(val x)|None=>payload vw false [] end.
Fixpoint packets (ys:list bytes)(vs:list (option bytes)):list (cursor bits):=match ys,vs with
 |q::rest,v::tail=>if ask q then (home q,read_payload q v)::packets rest tail else packets rest tail
 |_,_=>[] end.
Lemma each_row ys : forall src,Forall size_ok ys -> source_ok src ->
 let ls:=evaluated (phases cw vw)(donor src)(map(fun x=>opened(encoded x))ys) in
 Forall (spent 0) ls /\ map RadixReplyCollect.reply (filter(fun x=>negb(writing x)) ls)=
 packets ys (scan_words src (map emit ys)).
Proof.
 induction ys as [|x ys IH];intros src Sizes Valid;[split;constructor|].
 inversion Sizes as [|? ? [C V] Tail];subst.
 cbn [evaluated map packets scan_words];unfold encoded;unfold emit at 1.
 destruct(ask x)eqn:Q.
 - specialize (IH src Tail Valid). destruct IH as [S E].
   set (y:=local (phases cw vw) (opened (ask_raw (cmp x) (home x))) (donor src)).
   assert (I:writing y=false /\ RadixReplyCollect.reply y=(home x,read_payload x src)).
   { destruct src as [s|];[destruct Valid as [A B];apply present_reply;assumption|apply absent_reply;assumption]. }
   destruct I as [W R]. fold y. split.
   + constructor;[unfold spent;rewrite W;discriminate|exact S].
   + cbn [filter];rewrite W;cbn [negb map];cbn [latest map];f_equal;[exact R|unfold emit at 1;rewrite Q;exact E].
 - specialize(V eq_refl).
   assert (New:source_ok(Some x)) by (split;assumption).
   specialize (IH (Some x) Tail New);destruct IH as [S E].
   set (y:=local (phases cw vw)(opened(write_raw(cmp x)(val x)))(donor src)).
   destruct (@writer_state (phases cw vw)(opened(write_raw(cmp x)(val x)))(donor src)eq_refl) as [W [R A]].
   fold y in W,R,A. split.
   + constructor;[|exact S]. unfold spent;fold y;intro _W;rewrite R,A.
     change (length(skipn(length(phases cw vw))(false::cmp x++rev(val x)))+0<=0).
     rewrite skipn_all2;[reflexivity|]. unfold phases;rewrite length_app,!repeat_length;cbn [length].
     rewrite length_app,length_rev,C,V;lia.
   + cbn [filter];fold y;rewrite W;unfold emit at 1;rewrite Q;exact E.
Qed.
Lemma initial_items t:items(initial t)=map opened (RadixPartition.seq_of t).
Proof. induction t;cbn;rewrite ?map_app,?IHt1,?IHt2;reflexivity. Qed.
Lemma pointwise xs ys : forall vs,length vs=length ys ->
 (forall i q,nth_error ys i=Some q -> ask q=true ->nth_error vs i=Some(predecessor aw xs (address aw q))) ->
 packets ys vs=map (fun q=>(home q,read_payload q(predecessor aw xs(address aw q)))) (filter ask ys).
Proof.
 induction ys as [|q ys IH];intros [|v vs] L H;try reflexivity;try discriminate.
 cbn [packets filter];assert (T:packets ys vs=map (fun q=>(home q,read_payload q(predecessor aw xs(address aw q)))) (filter ask ys)).
 { apply IH;[cbn in L;lia|intros i q' E Q;exact(H(S i)q' E Q)]. }
 rewrite T;destruct(ask q)eqn:Q;[|reflexivity].
 specialize(H 0 q eq_refl Q);injection H as ->;reflexivity.
Qed.
Theorem collected_answers xs t:
 RadixPartition.seq_of t=map encoded(sorted aw xs) -> Forall size_ok xs ->
 let u:=final (phases cw vw)(initial t) in
 Forall (spent 0)(items u) /\
 Permutation (opt_contents(collect u)) (map (fun q=>(home q,read_payload q(predecessor aw xs(address aw q))))(filter ask xs)).
Proof.
 intros Rows Size u. assert (P:Permutation xs(sorted aw xs)) by apply sorted_permutation.
 assert (Good:Forall size_ok(sorted aw xs)) by (eapply Permutation_Forall;[exact P|exact Size]).
 destruct (@each_row (sorted aw xs) None Good I) as [S E].
 unfold u;rewrite collects,final_items,initial_items,Rows,map_map;split;[exact S|].
 change (donor None) with (@None bits) in E. rewrite E. rewrite (@pointwise xs (sorted aw xs)).
 - apply Permutation_map,perm_filter,Permutation_sym,P.
 - now rewrite scan_length,length_map.
 - intros i q H Q;apply nth_error_split in H as [before [after [F N]]].
   rewrite <-N;eapply carry_before;[exact P|apply sorted_order|apply sorted_stable|exact F|exact Q].
Qed.
End Data.
Print Assumptions collected_answers.
