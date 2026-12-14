From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Sorting.Permutation Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOrder RadixGroups RadixLevel RadixRankBits RadixAdjacent.
From PTSrk.ExplicitPTS.research Require RadixSortedRead.
Import ListNotations.
Set Implicit Arguments.

Lemma numbers_faithful a b : length a=length b -> (number a=number b <-> a=b).
Proof.
 revert b;induction a as [|x a IH];intros [|y b] W;try discriminate;[tauto|].
 injection W as W;split;[|congruence]. intro E;assert (H:x=y) by
 (pose proof (f_equal (fun n=>Nat.testbit n 0) E) as Eq;cbn beta in Eq; now rewrite !bit_zero in Eq).
 subst y;f_equal;apply (proj1 (IH b W));cbn [number] in E;lia.
Qed.
Section Records.
Context {A:Type}(key payload:A->list bool).
Definition saved (a:A):RadixAdjacent.row := (false,key a++payload a).
Definition coded (a:A) := (key a,key a++payload a).
Definition delta (x y:A) := negb (value key x =? value key y).
Definition swap_flag (x:RadixAdjacent.row) := (snd x,fst x).
Definition strip (a:A*nat) := (payload(fst a),snd a).
Fixpoint flagged (xs:list A) : list(list bool*bool) :=
 match xs with []=>[] | x::rest=>(payload x,delta x (hd x rest))::flagged rest end.
Lemma saved_disagree w x y : length(key x)=w -> length(key y)=w ->
 mismatch w (key x++payload x) (Some(key y++payload y)) = delta x y.
Proof.
 intros X Y;unfold mismatch,delta,value;f_equal;apply eq_true_iff_eq.
 rewrite agrees_keys by assumption;rewrite Nat.eqb_eq; symmetry;apply numbers_faithful;congruence.
Qed.
Lemma after_marks w xs : Forall (fun x=>length(key x)=w) xs ->
 map (fun '((d,bs),n)=>(skipn w bs,d || mismatch w bs n)) (scan_pairs (map saved xs) None)=flagged xs.
Proof.
 induction 1 as [|x xs X W IH];[reflexivity|]. cbn [map scan_pairs flagged];unfold saved at 1.
 cbn [fst snd orb];rewrite IH. rewrite skipn_app,<-X,skipn_all,Nat.sub_diag;cbn [skipn List.app].
 destruct xs as [|y ys];cbn [map hd];[unfold delta;rewrite Nat.eqb_refl;reflexivity|].
 cbn [snd saved orb]. f_equal;f_equal;apply saved_disagree;[reflexivity|inversion W;congruence].
Qed.
Lemma group_prefix xs : forall r, prefixes (flagged xs) r=map strip (label_rows (value key) xs r).
Proof.
 induction xs as [|x xs IH];intros r;[reflexivity|]. cbn [prefixes flagged label_rows map strip fst snd].
 rewrite IH;f_equal;f_equal. unfold RadixGroups.next_rank,delta.
 destruct (value key x =? value key (hd x xs));cbn;f_equal;lia.
Qed.
Lemma no_overflow xs : forall r, Forall (fun x=>snd x<r+length xs) (label_rows (value key) xs r).
Proof.
 induction xs as [|x xs IH];intros r;[constructor|]. cbn [label_rows length];constructor;[cbn;lia|].
 eapply Forall_impl;[|apply IH]. intros [a n] H;cbn [snd] in *;unfold RadixGroups.next_rank in H.
 destruct (value key x =? value key (hd x xs)) in H;lia.
Qed.
Theorem names_after_marking w f t xs :
 seq_of t=map saved xs -> Forall (fun x=>length(key x)=w) xs -> length xs<=2^f ->
 let marked:=Nat.iter w RadixAdjacent.pass t in
 RadixRankBits.result (Nat.iter f (@RadixRankBits.pass _) (seed (RadixSortedRead.rmap swap_flag marked))) =
 map strip (label_rows (value key) xs 0).
Proof.
 intros Contents Width Capacity marked. rewrite prefix_readback,RadixSortedRead.mapped_contents.
 unfold marked;rewrite marked_rows,Contents,map_map.
 match goal with |- context [prefixes ?ys 0] => assert (E:ys=flagged xs) end.
 { rewrite <-(after_marks Width);apply map_ext;intros [[d bs] n];reflexivity. }
 rewrite E,group_prefix,map_map.
 apply map_ext_in;intros [a n] P;change ((payload a,n mod 2^f)=(payload a,n));f_equal;apply Nat.mod_small.
 pose proof (proj1(Forall_forall _ _) (no_overflow xs 0) (a,n) P);cbn in H;lia.
Qed.
Lemma coded_sort w xs : sorted_values fst w (map coded xs)=map coded (sorted_values key w xs).
Proof.
 induction w as [|w IH];[reflexivity|]. cbn [sorted_values];rewrite IH;clear IH;unfold split_values;rewrite map_app.
 f_equal;induction (sorted_values key w xs) as [|a ys IH'];cbn [map filter];[reflexivity| |reflexivity|];
 change (RadixOrder.digit fst w (coded a)) with (RadixOrder.digit key w a);destruct (RadixOrder.digit key w a);cbn;congruence.
Qed.
End Records.
Print Assumptions names_after_marking.
