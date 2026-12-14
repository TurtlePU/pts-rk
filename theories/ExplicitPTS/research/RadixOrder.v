From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU PRAMRadix.
From PTSrk.ExplicitPTS.research Require Import RadixPartition.
Import ListNotations.
Set Implicit Arguments.

(** The payload may be an arbitrary record. The pass reads the head of its
    private cursor. [key] describes the original key attached at setup. *)
Section Order.
Context {A : Type} (key : A -> list bool).
Definition value (a : A) := number (key a).
Definition pending j (a : A) := (skipn j (key a),a).
Definition digit j (a : A) := hd false (skipn j (key a)).
Definition split_values j (xs : list A) :=
  filter (fun a => negb (digit j a)) xs ++ filter (digit j) xs.
Fixpoint sorted_values w (xs : list A) :=
  match w with 0 => xs | S j => split_values j (sorted_values j xs) end.

Lemma next_digit bs : forall j,
  Nat.testbit (number bs) j = hd false (skipn j bs).
Proof.
  induction bs as [|b bs IH]; intros [|j]; try apply bit_zero.
  - change (Nat.testbit 0 (S j) = false). apply Nat.bits_0.
  - now rewrite bit_succ.
Qed.

Lemma digit_value j a : digit j a=Nat.testbit (value a) j.
Proof. symmetry;apply next_digit. Qed.

Lemma cursor_pop j a :
  pop_bit (pending j a) = (digit j a, pending (S j) a).
Proof.
  unfold pending, digit.
  replace (skipn (S j) (key a)) with (tl (skipn j (key a))).
  - destruct (skipn j (key a)); reflexivity.
  - generalize (key a); induction j; intros [|x xs]; cbn; auto.
Qed.

Lemma select_pending j b xs :
  selected pop_bit b (map (pending j) xs) =
  map (pending (S j)) (filter (fun a => Bool.eqb (digit j a) b) xs).
Proof.
  induction xs as [|x xs IH]; [reflexivity|].
  cbn [map]. unfold selected in *; cbn [filter].
  rewrite cursor_pop. cbn [fst]. destruct (Bool.eqb (digit j x) b);
    cbn [map]; rewrite ?cursor_pop, IH; reflexivity.
Qed.

Lemma pass_pending j t xs :
  opt_contents t = map (pending j) xs ->
  opt_contents (pass_map pop_bit t) = map (pending (S j)) (split_values j xs).
Proof.
  intro E; rewrite pass_map_contents, E, !select_pending.
  unfold split_values. rewrite map_app.
  assert (F : forall x, Bool.eqb (digit j x) false = negb (digit j x))
    by (intro x; destruct (digit j x); reflexivity).
  assert (T : forall x, Bool.eqb (digit j x) true = digit j x)
    by (intro x; destruct (digit j x); reflexivity).
  now rewrite (filter_ext _ _ F), (filter_ext _ _ T).
Qed.

Theorem cursor_sort_contents w t xs :
  opt_contents t = map (pending 0) xs ->
  opt_contents (Nat.iter w (pass_map (@pop_bit A)) t) =
     map (pending w) (sorted_values w xs).
Proof.
  intro E; induction w as [|w IH]; [exact E|apply pass_pending; exact IH].
Qed.

Lemma split_permutation j xs : Permutation xs (split_values j xs).
Proof.
  unfold split_values; induction xs as [|x xs IH]; cbn; [constructor|].
  destruct (digit j x); cbn.
  - eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
  - now apply perm_skip.
Qed.

Lemma sorted_permutation w xs : Permutation xs (sorted_values w xs).
Proof.
  induction w; [apply Permutation_refl|].
  eapply Permutation_trans; [exact IHw|apply split_permutation].
Qed.

Lemma numeric_values w xs :
 map value (sorted_values w xs) = PRAMRadix.radix w (map value xs).
Proof.
  induction w; [reflexivity|].
  cbn [sorted_values PRAMRadix.radix]. rewrite <- IHw.
  unfold split_values, partition_bank; rewrite map_app.
  generalize (sorted_values w xs); intro ys.
  assert (F : forall (p:nat->bool), map value (filter (fun x => p(value x)) ys) =
           filter p (map value ys)).
  { intros p; induction ys as [|x ys IH]; cbn; [reflexivity|].
    destruct (p (value x)); cbn; congruence. }
  rewrite <- !F. f_equal;apply f_equal,filter_ext;intro x;now rewrite digit_value.
Qed.

Lemma filter_same_bit (p b:A->bool) xs v :
 (forall a, p a = true -> b a = v) ->
 filter p (filter b xs) = if v then filter p xs else [].
Proof.
  intro E; induction xs as [|x xs IH]; [destruct v;reflexivity|].
  cbn [filter]; destruct (p x) eqn:P.
  - rewrite (E x P); destruct v; cbn [filter]; rewrite ?P, IH; reflexivity.
  - destruct (b x),v; cbn [filter]; rewrite ?P, IH; reflexivity.
Qed.

Lemma sorted_stable w xs k :
 filter (fun x => value x =? k) (sorted_values w xs) = filter (fun x => value x =? k) xs.
Proof.
  induction w as [|j IH]; [reflexivity|].
  cbn [sorted_values]. unfold split_values. rewrite filter_app.
  set (p:=fun x=>value x =? k).
  assert (B : forall a, p a=true -> digit j a=Nat.testbit k j)
    by (intros a V; unfold p in V; apply Nat.eqb_eq in V; now rewrite digit_value,V).
  assert (B0 : forall a, p a=true -> negb (digit j a)=negb (Nat.testbit k j))
    by (intros a V; exact (f_equal negb (B a V))).
  rewrite (filter_same_bit p (fun a=>negb (digit j a)) (sorted_values j xs)
              (v:=negb (Nat.testbit k j)) B0),
          (filter_same_bit p (digit j) (sorted_values j xs) (v:=Nat.testbit k j) B).
  destruct (Nat.testbit k j); cbn; rewrite ?app_nil_r; exact IH.
Qed.

(** The actual cursor sort returns all the original payloads in numeric key order.
    Every subsequence with a given key retains its original order, including ties. *)
Theorem cursor_sort_correct w t xs :
  opt_contents t = map (pending 0) xs ->
  Forall (fun a => length (key a) <= w) xs ->
  let ys := map (@snd (list bool) A) (opt_contents (Nat.iter w (pass_map (@pop_bit A)) t)) in
  Permutation xs ys /\ StronglySorted Nat.le (map value ys) /\
  forall k, filter (fun x => value x =? k) ys = filter (fun x => value x =? k) xs.
Proof.
  intros E Width. rewrite cursor_sort_contents with (xs:=xs) by assumption.
  rewrite map_map. change (map (fun a:A=>a) (sorted_values w xs)) with
    (map (fun a:A=>a) (sorted_values w xs)).
  rewrite map_id. split; [apply sorted_permutation|]. split; [|apply sorted_stable].
  rewrite numeric_values. apply (radix_sorted w).
  rewrite Forall_map. eapply Forall_impl; [|exact Width].
  intros a L; unfold value. eapply Nat.lt_le_trans; [apply word_range|].
  now apply Nat.pow_le_mono_r.
Qed.
End Order.

Print Assumptions cursor_sort_contents.
Print Assumptions cursor_sort_correct.
