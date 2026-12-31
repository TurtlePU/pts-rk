From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixOrder RadixWork RadixPorts.
Set Implicit Arguments.

(** The endpoints are actual diagrams. The output permutation, order and
    equal-key subsequences below refer to the leaves of the final diagram.
    Empty banks, zero width and short keys with implicit high zeros are allowed. *)
Theorem verified_sort (key:bytes -> list bool) (w:nat) (input:bank bytes) xs :
  opt_contents input = map (RadixOrder.pending key 0) xs ->
  Forall (fun a => length (key a) <= w) xs ->
  forall (A:Set) (i:A), exists out d work,
    RAMPortTrace.path positive table (diagram (Loop w input) (var i)) d work
      (diagram (Answer out) (var i)) /\
    d <= 1 + w*(3*(opt_height input+w)+4) /\
    w*opt_leaves input+1 <= work <= 1+w*(5*opt_leaves input+3) /\
    let ys := map (@snd (list bool) bytes) (opt_contents out) in
    Permutation xs ys /\ StronglySorted Nat.le (map (RadixOrder.value key) ys) /\
    forall k, filter (fun a=>RadixOrder.value key a =? k) ys =
              filter (fun a=>RadixOrder.value key a =? k) xs.
Proof.
  intros Contents Width A i.
  destruct (sort_execution w input) as [d [v [Exec [Time Cost]]]].
  exists (Nat.iter w (pass_map (@pop_bit bytes)) input),d,v.
  split;[apply transport,Exec|]. split;[exact Time|]. split;[exact Cost|].
  apply cursor_sort_correct;assumption.
Qed.

Print Assumptions verified_sort.
