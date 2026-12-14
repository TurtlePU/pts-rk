From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts RadixSortedRead
 RadixScatter RadixScatterPair RadixOccurrenceGroups RadixScatterNextInputs.
From PTSrk.ExplicitPTS.research Require RadixScatterPairPorts.
Import ListNotations.
Set Implicit Arguments.

Lemma below_home h k (vs:list bytes):forall i,length k=h->number k<i->i+length vs<=2^h->
 pick_list(match_key k)(addressed h i vs)=[].
Proof. induction vs;intros i Wid Le Cap;[reflexivity|].
 cbn [addressed pick_list];rewrite full_match by(now rewrite digits_length).
 destruct(eqbits(digits h i)k)as [E|];[rewrite <-E,digits_number in Le by(cbn [length]in Cap;lia);lia|].
 apply IHvs;cbn [length]in Cap;lia.
Qed.
Lemma unique_home h k (vs:list bytes):forall i,length k=h->i+length vs<=2^h->
 pick_list(match_key k)(addressed h i vs)=match RadixScatterPairPorts.locate h i vs k with Some x=>[idle x]|None=>[]end.
Proof. induction vs;intros i Wid Cap;[reflexivity|].
 cbn [addressed pick_list RadixScatterPairPorts.locate];rewrite full_match by(now rewrite digits_length).
 destruct(eqbits(digits h i)k)as [E|];[|apply IHvs;cbn [length]in Cap;lia].
 rewrite below_home;[reflexivity|assumption|rewrite <-E,digits_number;cbn [length]in Cap;lia|cbn [length]in Cap;lia].
Qed.
Theorem dense_return h input (vs:list bytes):length vs<=2^h->
 Permutation(opt_contents input)(addressed h 0 vs)->
 returned h input=option_map(rmap idle)(pack_rows h vs).
Proof. intros Cap P;rewrite sorted_shape,<-(indexed_packing h vs Cap),<-RadixScatterPairPorts.indexed_map.
 unfold RadixScatterPairPorts.indexed;apply trie_ext;intros k K;rewrite Nat.add_0_r in K.
 pose proof(pick_perm(match_key k) P)as T;rewrite unique_home in T by lia.
 rewrite RadixScatterPairPorts.locate_map;destruct(RadixScatterPairPorts.locate h 0 vs k)as [x|]eqn:E;cbn [option_map].
 - apply (small_keep _ (Some(idle x)));rewrite keep_contents;now apply Permutation_length_1_inv.
 - apply (small_keep _ None);rewrite keep_contents;apply Permutation_nil,Permutation_sym,T.
Qed.
Print Assumptions dense_return.

Lemma pack_map {A B} h(f:A->B)(xs:list A):length xs<=2^h ->
 pack_rows h(map f xs)=option_map(rmap f)(pack_rows h xs).
Proof. intro Cap;rewrite <-!indexed_packing by (rewrite ?length_map;assumption);apply RadixScatterPairPorts.indexed_map. Qed.
Lemma map_twice {A B C}(f:B->C)(g:A->B)(t:rope A):rmap f(rmap g t)=rmap(fun x=>f(g x))t.
Proof. induction t;cbn [rmap];congruence. Qed.
