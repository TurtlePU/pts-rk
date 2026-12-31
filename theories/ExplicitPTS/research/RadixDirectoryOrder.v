From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixDenseRows RadixScatterPair RadixScatterPairPorts.
Import ListNotations.
Set Implicit Arguments.
Lemma locate_word {A} h (xs:list A) : forall i k,
 i+length xs<=2^h -> length k=h -> locate h i xs k=
 if i<=?number k then nth_error xs (number k-i) else None.
Proof.
 induction xs as [|x xs IH];intros i k C W.
 - cbn [locate];destruct (i<=?number k);[destruct (number k-i)|];reflexivity.
 - cbn [length] in C;cbn [locate].
   assert (E:digits h i=k <-> i=number k).
   { rewrite <-(digits_number h i ltac:(lia)) at 2;apply iff_sym,numbers_faithful;rewrite digits_length;congruence. }
   destruct(eqbits (digits h i) k)as [Same|Other].
   + apply E in Same;rewrite <-Same,Nat.leb_refl,Nat.sub_diag;reflexivity.
   + rewrite IH by assumption || lia. destruct(i<=?number k)eqn:Le.
     * apply Nat.leb_le in Le;assert (i<number k) by (assert(i<>number k)by tauto;lia).
       rewrite (proj2(Nat.leb_le _ _) H);replace (number k-i) with (S(number k-S i)) by lia;reflexivity.
     * apply Nat.leb_gt in Le;rewrite (proj2(Nat.leb_gt (S i) (number k)) ltac:(lia));reflexivity.
Qed.
Lemma split_first {A} n m (xs:list A):firstn (n+m) xs=firstn n xs++firstn m (skipn n xs).
Proof. revert xs;induction n;intros [|x xs];cbn;rewrite ?firstn_nil;congruence. Qed.
Lemma skip_twice {A} n m (xs:list A):skipn n(skipn m xs)=skipn(m+n)xs.
Proof. revert xs;induction m;intros [|x xs];cbn;rewrite ?skipn_nil;congruence. Qed.
Lemma index_tail {A} (xs:list A) n:nth_error xs n=hd_error(skipn n xs).
Proof. revert xs;induction n;intros [|x xs];cbn;auto. Qed.
Lemma trie_segment {A} h (xs:list A) : forall hi,
 opt_contents(trie h (fun k=>option_map Leaf(nth_error xs(number k))) hi)=
 firstn (2^h) (skipn (2^h*number hi) xs).
Proof.
 induction h as [|h IH];intro hi.
 - cbn [Nat.pow trie];rewrite Nat.mul_1_l. rewrite index_tail.
   destruct (skipn (number hi) xs);reflexivity.
 - cbn [trie];rewrite append_contents,!IH. cbn [number Nat.b2n].
   set (k:=2^h);replace (2^S h) with (k+k) by (unfold k;cbn;lia).
   rewrite split_first,skip_twice.
   replace (k*(0+2*number hi)) with ((k+k)*number hi) by nia.
   replace (k*(1+2*number hi)) with ((k+k)*number hi+k) by nia;reflexivity.
Qed.
Lemma trie_height {A} h (lookup:list bool->option A):forall hi,
 opt_height(trie h (fun k=>option_map Leaf(lookup k))hi)<=h.
Proof. induction h;intro;cbn [trie];[destruct(lookup hi);reflexivity|].
 specialize(IHh(false::hi)) as L;specialize(IHh(true::hi))as R.
 destruct(trie h _ (false::hi)),(trie h _ (true::hi));cbn in *;lia.
Qed.
Theorem indexed_order {A} h (xs:list A):length xs<=2^h ->
 opt_contents(indexed h xs)=xs /\ opt_height(indexed h xs)<=h.
Proof.
 intro Count;unfold indexed;split;[|apply trie_height].
 transitivity (opt_contents(trie h (fun k=>option_map Leaf(nth_error xs(number k))) [])).
 - f_equal;apply trie_ext;intros k W;rewrite locate_word by (cbn in *;lia).
   rewrite Nat.sub_0_r;reflexivity.
 - rewrite trie_segment;cbn [number];rewrite Nat.mul_0_r;cbn [skipn];apply firstn_all2;assumption.
Qed.
Print Assumptions indexed_order.
