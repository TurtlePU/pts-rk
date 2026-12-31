From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU PRAMRadix RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOrder RadixPorts RadixScan RadixPrepare
  RadixPreparePorts RadixWordScan RadixReadPorts RadixSortedRead RadixLookup.
Import ListNotations.
Set Implicit Arguments.

Definition record (x:bytes):row := (negb (ask x),x).
Definition packed (x:bytes):=RadixSortedRead.emit (record x).
Definition key_for w (r:row):=RadixLookup.key w (snd r).
Definition sorted w xs:=sorted_values (RadixLookup.key w) (S w) xs.

Lemma filter_commutes {A B} (f:A->B)(p:A->bool)(q:B->bool) xs:
  (forall x,q(f x)=p x) -> filter q(map f xs)=map f(filter p xs).
Proof. intro E;induction xs;[reflexivity|];cbn;rewrite E;destruct(p a);cbn;congruence. Qed.
Lemma sort_commutes {A B} (f:A->B) (ka:A->bytes)(kb:B->bytes) xs n :
  (forall x,kb(f x)=ka x) -> sorted_values kb n (map f xs)=map f(sorted_values ka n xs).
Proof.
  intro E;induction n;[reflexivity|]. cbn [sorted_values];rewrite IHn.
  unfold split_values;rewrite map_app;f_equal;apply filter_commutes;intro x;unfold digit,value;now rewrite E.
Qed.
Lemma sorts_packed w xs : sorted_values (fun x=>key_for w (row_of x)) (S w) (map packed xs)=
  map packed (sorted w xs).
Proof. apply sort_commutes;intro x;unfold packed,key_for;rewrite decode_emit;reflexivity. Qed.
Lemma all_words w t :
  read_words (key_for w) (S w) (rmap record t) =
  scan_words None (map RadixLookup.emit (sorted w (RadixPartition.seq_of t))).
Proof.
  unfold read_words,ordered;rewrite mapped_contents,map_map.
  change (scan_words None (map (fun bs=>as_word(row_of bs)) (sorted_values
    (fun x=>key_for w (row_of x)) (S w) (map packed (RadixPartition.seq_of t)))) = scan_words None(map RadixLookup.emit (sorted w (RadixPartition.seq_of t)))).
  rewrite sorts_packed,map_map;f_equal;apply map_ext;intro x;unfold packed;rewrite decode_emit.
  unfold record,as_word,RadixLookup.emit;destruct(ask x);reflexivity.
Qed.
Lemma sorted_order w xs: StronglySorted Nat.le (map(code w)(sorted w xs)).
Proof.
  unfold sorted,code;rewrite numeric_values;apply radix_sorted.
  apply Forall_forall;intros x H;apply in_map_iff in H as [a [<- _]].
  eapply Nat.lt_le_trans;[apply word_range|];apply Nat.pow_le_mono_r;[lia|].
  unfold RadixLookup.key;rewrite length_firstn;lia.
Qed.
Definition pick (planes:list RadixScan.bank) j i:tag :=
  nth i (nth j (map RadixScan.seq_of planes) []) None.
Definition read_lane bits planes i : word :=
  match pick planes 0 i with Some true=>Some(map(fun j=>match pick planes (S j) i with Some b=>b|None=>false end) (seq 0 bits))
  | _=>None end.
Lemma pick_correct bits planes vs i src :
 map RadixScan.seq_of planes=map(fun j=>map(bit_at j)vs)(seq 0 (S bits)) ->
 nth_error vs i=Some src ->
 forall j,j<=bits->pick planes j i=bit_at j src.
Proof.
  intros P I j J;unfold pick;rewrite P.
  assert (At:nth_error (map(fun k=>map(bit_at k)vs)(seq 0 (S bits))) j=Some(map(bit_at j)vs)).
  { rewrite nth_error_map,nth_error_seq;destruct (j <? S bits) eqn:B;
      [reflexivity|apply Nat.ltb_ge in B;lia]. }
  rewrite (nth_error_nth _ _ _ At);apply nth_error_nth;now rewrite nth_error_map,I.
Qed.
Lemma decode_lane bits planes i v :
 (forall j,j<=bits -> pick planes j i=bit_at j v) ->
 (forall x,v=Some x->length x=bits) -> read_lane bits planes i=v.
Proof.
 intros P L;unfold read_lane;rewrite P by lia. destruct v as [x|];[|reflexivity].
 cbn [bit_at option_map];f_equal. rewrite <- (L x eq_refl).
 rewrite <- (from_indices x false) at 2;apply map_ext_in;intros j J;apply in_seq in J.
 rewrite P by (rewrite <- (L x eq_refl);lia);reflexivity.
Qed.

(** The output is read from the actual plane roots. The address/group test
    is applied to those readback bits. Its graph realization and the
    return-home transpose are separate from the path measured here. *)
Theorem verified_lookup {A:Set} w bits (t:rope bytes) (o:term RadixPreparePorts.symbol A) :
  Forall (fun x=>length x=bits) (RadixPartition.seq_of t) ->
  let xs:=RadixPartition.seq_of t in let ys:=sorted w xs in
  let K:=RadixPartition.leaves t in let kw:=S w in let G:=RadixPartition.height t+kw in
  exists planes d c,
    RAMPortTrace.path RadixPreparePorts.positive RadixPreparePorts.table
      (physical_input (key_for w) kw (rmap record t) o) d c (ret (vec planes) o) /\
    d<=1+kw*(3*G+4)+(G+1)*(3*bits+10)+2+(bits+1)*(6*G+5) /\
    c<=1+kw*(5*K+3)+K*(12*bits+21)+2 /\
    forall before q after,ys=before++q::after -> ask q=true ->
    let v:=read_lane bits planes (length before) in
    v=predecessor w xs (address w q) /\
    (forall fw,check_source true w fw q v=
      last_item(filter(fun x=>code w x =? 2*address w q)xs)) /\
    (forall fw,check_source false w fw q v=reference false w fw xs q).
Proof.
  intros Size xs ys K kw G.
  assert (W:fixed bits (rmap record t)) by (unfold fixed;rewrite mapped_contents,Forall_map;exact Size).
  assert (KeyWidth:Forall (fun a=>length(key_for w a)<=kw) (RadixPartition.seq_of(rmap record t))).
  { apply Forall_forall;intros a _;unfold key_for,RadixLookup.key,kw;rewrite length_firstn;lia. }
  destruct (@verified_sorted_read A (key_for w) kw (rmap record t) bits o KeyWidth W)
    as [planes [d [c [Run [D [C Read]]]]]].
  destruct (mapped_shape record t) as [L H]. rewrite L in C;rewrite H in D.
  exists planes,d,c;split;[exact Run|];split;[exact D|];split;[exact C|].
  unfold kw in Read;rewrite all_words in Read.
  intros before q after Rows Query v.
  pose proof (@carry_before w xs ys before q after (sorted_permutation _ _ _) (sorted_order w xs)
    (sorted_stable _ _ _) Rows Query) as Pred.
  assert (V:v=predecessor w xs (address w q)).
  { unfold v;apply decode_lane;[eapply (@pick_correct bits planes _ (length before) _ Read Pred)|].
    intros x Found;unfold predecessor in Found;apply last_member,filter_In in Found as [X _].
    now apply (proj1(Forall_forall _ _)Size x). }
  rewrite V;split;[reflexivity|];split;intro fw;[apply exact_read|reflexivity].
Qed.
Print Assumptions verified_lookup.
