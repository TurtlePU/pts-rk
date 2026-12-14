From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector PRAMRadix PRAMScan.
From PTSrk.ExplicitPTS.research Require Import RadixOrder RadixPartition.
Import ListNotations.
Set Implicit Arguments.

(** The first group receives [r]. Each following record adds the
    adjacent-change flag to the rank of its predecessor. *)
Definition next_rank (r x y : nat) := if x =? y then r else S r.

Fixpoint scan_groups (r : nat) (xs : list nat) : list (nat*nat) :=
  match xs with
  | [] => []
  | x :: tail => (x,r) :: scan_groups (next_rank r x (hd x tail)) tail
  end.

Lemma scan_keys xs : forall r, map (@fst nat nat) (scan_groups r xs) = xs.
Proof. induction xs; intro; cbn; congruence. Qed.

Lemma scan_member xs r x i : In (x,i) (scan_groups r xs) -> In x xs.
Proof. intro H; rewrite <- (scan_keys xs r); exact (in_map (@fst nat nat) _ _ H). Qed.

Lemma scan_bounds xs : forall r x i, In (x,i) (scan_groups r xs) ->
  r<=i<r+length xs.
Proof.
  induction xs as [|a xs IH]; intros r x i M; cbn in M; [contradiction|].
  destruct M as [E|M]; [injection E as <- <-;cbn;lia|].
  specialize (IH _ _ _ M); unfold next_rank in IH; destruct (_ =? _);cbn;lia.
Qed.

Lemma head_lower x xs y : StronglySorted Nat.le (x::xs) -> In y (x::xs) -> x<=y.
Proof.
  intros S [<-|M]; [lia|]. inversion S; subst.
  match goal with F: Forall _ xs |- _ => now apply (proj1 (Forall_forall _ _) F) end.
Qed.

Lemma head_rank xs : forall x r y i, StronglySorted Nat.le (x::xs) ->
  In (y,i) (scan_groups r (x::xs)) -> (r=i <-> x=y).
Proof.
  induction xs as [|a xs IH]; intros x r y i S M.
  - cbn in M; destruct M as [E|[]];injection E as <- <-;tauto.
  - cbn [scan_groups] in M;destruct M as [E|M]; [injection E as <- <-;tauto|].
    change (In (y,i) (scan_groups (next_rank r x a) (a::xs))) in M.
    inversion S as [|? ? T F];subst.
    pose proof (scan_member _ _ _ _ M) as Y.
    unfold next_rank in M. destruct (x =? a) eqn:E.
    + apply Nat.eqb_eq in E;subst;now apply IH.
    + apply Nat.eqb_neq in E.
      assert (B:x<=a) by (inversion F;assumption).
      pose proof (head_lower T Y) as A.
      pose proof (scan_bounds _ _ _ _ M) as V. lia.
Qed.

Theorem scan_groups_exact xs : forall r x y i j, StronglySorted Nat.le xs ->
  In (x,i) (scan_groups r xs) -> In (y,j) (scan_groups r xs) ->
  (i=j <-> x=y).
Proof.
  induction xs as [|a xs IH];intros r x y i j S M N;[contradiction|].
  destruct M as [M|M].
  - injection M as <- <-;exact (@head_rank _ _ _ _ _ S N).
  - destruct N as [N|N].
    + injection N as <- <-;pose proof (@head_rank xs a r x i S (or_intror M)) as H. split; intro E; symmetry;apply H;symmetry;assumption.
    + inversion S; subst;eapply IH;eassumption.
Qed.


Definition change_bit (a b : nat) := if a =? b then 0 else 1.
Lemma next_rank_add r a b : next_rank r a b = r+change_bit a b.
Proof. unfold next_rank,change_bit;destruct (_ =? _);lia. Qed.

Lemma change_refl x : change_bit x x=0.
Proof. unfold change_bit;now rewrite Nat.eqb_refl. Qed.

Definition adjacent_change (xs:list nat) (i:nat) :=
  change_bit (nth i xs 0) (nth (S i) xs 0).

Lemma scanned_prefix xs : forall r i, i<length xs ->
  nth_error (scan_groups r xs) i =
    Some (nth i xs 0,r+PRAMScan.prefix (adjacent_change xs) i).
Proof.
  induction xs as [|x xs IH];intros r [|i] Bound;try (cbn in Bound;lia).
  - cbn [scan_groups nth_error nth PRAMScan.prefix];now rewrite Nat.add_0_r.
  - destruct xs as [|a xs];[cbn in Bound;lia|].
    change (nth_error (scan_groups (next_rank r x a) (a::xs)) i =
      Some (nth i (a::xs) 0,r+PRAMScan.prefix (adjacent_change (x::a::xs)) (S i))).
    rewrite IH by (cbn [length] in Bound |- *;lia).
    rewrite prefix_shift,next_rank_add.
    change (Some (nth i (a::xs) 0, r+change_bit x a + PRAMScan.prefix (adjacent_change (a::xs)) i) =
      Some (nth i (a::xs) 0,r+(change_bit x a+PRAMScan.prefix (adjacent_change (a::xs)) i))).
    now rewrite Nat.add_assoc.
Qed.

Fixpoint changes (xs:list nat) : nat :=
  match xs with []=>0 | a::ys => change_bit a (hd a ys) + changes ys end.

Lemma changes_app xs ys : xs<>[] -> ys<>[] ->
  changes (xs++ys) = changes xs+change_bit (last xs 0) (hd 0 ys)+changes ys.
Proof.
  induction xs as [|x xs IH];intros X Y;[congruence|].
  destruct xs as [|a xs],ys as [|b ys];try congruence.
  - cbn [app changes hd last]; rewrite change_refl;lia.
  - change (change_bit x a + changes ((a::xs)++b::ys)=
        change_bit x a + changes (a::xs) + change_bit (last (a::xs) 0) b + changes (b::ys)).
    rewrite IH by discriminate. cbn [hd];lia.
Qed.

Lemma scan_groups_app xs ys : forall r, xs<>[] -> ys<>[] ->
  scan_groups r (xs++ys) = scan_groups r xs ++
  scan_groups (r+changes xs+change_bit (last xs 0) (hd 0 ys)) ys.
Proof.
  induction xs as [|x xs IH];intros r X Y;[congruence|].
  destruct xs as [|a xs],ys as [|b ys];try congruence.
  - change ((x,r)::scan_groups (next_rank r x b) (b::ys) =
            (x,r)::scan_groups (r+(change_bit x x+0)+change_bit x b) (b::ys)).
    f_equal. rewrite next_rank_add;rewrite change_refl;f_equal;lia.
  - change ((x,r)::scan_groups (next_rank r x a) ((a::xs)++b::ys) =
            (x,r)::(scan_groups (next_rank r x a) (a::xs) ++
            scan_groups (r+(change_bit x a+changes (a::xs))+change_bit (last (a::xs) 0) b) (b::ys))).
    f_equal. rewrite IH by discriminate. cbn [hd];f_equal. rewrite next_rank_add;f_equal;lia.
Qed.

(** The upward traversal leaves one offset on each fork. Its summary carries
    only the two endpoint keys and the number of changes inside the subtree.
    The downward traversal passes the initial rank to the left child and
    its sum with the saved offset to the right child. *)
Record summary := Summary { first_key:nat; last_key:nat; transitions:nat }.
Inductive marked (A:Type) := Item (a:A) | Branch (offset:nat) (l r:marked A).
Arguments Item {A} _.
Arguments Branch {A} _ _ _.
Section RankRope.
Context {A:Type} (key:A->nat).

Fixpoint upward (t:rope A) : marked A * summary :=
  match t with
  | Leaf a => (Item a,Summary (key a) (key a) 0)
  | Fork l r =>
    let '(ll,u) := upward l in let '(rr,v) := upward r in
    let offset:=transitions u + change_bit (last_key u) (first_key v) in
    (Branch offset ll rr,Summary (first_key u) (last_key v) (offset+transitions v))
  end.

Fixpoint downward (r:nat) (t:marked A) : rope (A*nat) :=
  match t with
  | Item a => Leaf (a,r)
  | Branch offset a b => Fork (downward r a) (downward (r+offset) b)
  end.

Definition keys_of (t:rope A) := map key (seq_of t).
Lemma keys_nonempty (t:rope A) : keys_of t <> [].
Proof.
  unfold keys_of. intro E;apply map_eq_nil in E.
  induction t; cbn [seq_of] in E;[discriminate|].
  apply app_eq_nil in E;intuition.
Qed.

Lemma keys_fork l r : keys_of (Fork l r) = keys_of l ++ keys_of r.
Proof. unfold keys_of;cbn [seq_of];apply map_app. Qed.

Lemma endpoints_app (xs ys:list nat) : xs<>[] -> ys<>[] ->
  hd 0 (xs++ys)=hd 0 xs /\ last (xs++ys) 0=last ys 0.
Proof.
  induction xs as [|a xs IH];intros X Y;[congruence|];split;[reflexivity|].
  destruct xs as [|b xs];[destruct ys;[congruence|reflexivity]|].
  exact (proj2 (IH ltac:(discriminate) Y)).
Qed.

Definition tagged (p:A*nat) := (key (fst p),snd p).

Theorem rope_scan t : let '(m,u):=upward t in let xs:=keys_of t in
  first_key u=hd 0 xs /\ last_key u=last xs 0 /\ transitions u=changes xs /\
  forall r, map tagged (seq_of (downward r m)) = scan_groups r xs.
Proof.
  induction t as [a|l IH r IR].
  - cbn [upward keys_of seq_of map downward tagged changes hd last scan_groups first_key last_key transitions].
    unfold change_bit;rewrite Nat.eqb_refl;auto.
  - cbn [upward]. destruct (upward l) as [ll u], (upward r) as [rr v].
    cbn beta zeta iota in IH,IR |- *.
    destruct IH as [U [V [C ScanL]]],IR as [P [Q [D ScanR]]].
    rewrite keys_fork, U,V,C,P,Q,D.
    pose proof (keys_nonempty l) as Left;pose proof (keys_nonempty r) as Right.
    rewrite (@changes_app _ _ Left Right).
    destruct (@endpoints_app _ _ Left Right) as [F G]. rewrite F,G.
    repeat split. intro start;cbn [downward seq_of];rewrite map_app,ScanL,ScanR.
    rewrite scan_groups_app by assumption. rewrite ?V,?C,?P. rewrite Nat.add_assoc. reflexivity.
Qed.

Fixpoint marked_nodes (t:marked A) : nat :=
  match t with Item _ => 1 | Branch _ l r => S (marked_nodes l + marked_nodes r) end.
Fixpoint marked_height (t:marked A) : nat :=
  match t with Item _ => 0 | Branch _ l r => S (Nat.max (marked_height l) (marked_height r)) end.
Lemma saved_shape t :
  marked_nodes (fst (upward t)) = nodes t /\ marked_height (fst (upward t)) = height t.
Proof.
  induction t as [a|l L r R]; [auto|].
  cbn [upward]; destruct (upward l),(upward r);
  cbn [fst marked_nodes marked_height nodes height] in *;intuition congruence.
Qed.

(** Number of word-operation sites in the upward and downward traversals
    together, and twice their longest root-to-leaf path. *)
Theorem scan_visits t :
  nodes t + marked_nodes (fst (upward t)) + 2 = 4*leaves t /\
  S (height t) + S (marked_height (fst (upward t))) = 2*S (height t).
Proof. destruct (saved_shape t) as [-> ->];pose proof (rope_nodes t);lia. Qed.

End RankRope.

(** [lookup_rank] projects an already emitted group number. Sorting and
    the adjacent-change scan produce all the (key,rank) records in one batch. *)
Fixpoint lookup_rank (x : nat) (rows : list (nat*nat)) :=
  match rows with
  | [] => 0
  | (y,r)::ys => if x =? y then r else lookup_rank x ys
  end.

Lemma lookup_in x rows : In x (map (@fst nat nat) rows) ->
  In (x,lookup_rank x rows) rows.
Proof.
  induction rows as [|[y r] ys IH];cbn; [tauto|].
  destruct (x =? y) eqn:E.
  - apply Nat.eqb_eq in E;subst;auto.
  - apply Nat.eqb_neq in E;intros [Y|Y];[congruence|auto].
Qed.

Definition pair_max (xs:list (nat*nat)) :=
  fold_right Nat.max 0 (map (fun p=>Nat.max (fst p) (snd p)) xs).
Definition field_width xs := Nat.log2_up (S (pair_max xs)).
Definition pair_word w (p:nat*nat) := digits w (snd p) ++ digits w (fst p).

Lemma pair_max_bound xs p : In p xs -> fst p <= pair_max xs /\ snd p <= pair_max xs.
Proof.
  unfold pair_max; induction xs as [|x xs IH];cbn [In map fold_right]; [tauto|].
  intros [<-|M]; [|specialize (IH M)];lia.
Qed.

Lemma pair_word_value w p : fst p < 2^w -> snd p < 2^w ->
  value (pair_word w) p = snd p + 2^w * fst p.
Proof. intros L R;unfold value,pair_word;now rewrite number_app,digits_length,!digits_number. Qed.

Lemma field_fits xs p : In p xs -> fst p < 2^field_width xs /\ snd p < 2^field_width xs.
Proof.
  intro M;pose proof (pair_max_bound _ _ M) as B.
  assert (W:S(pair_max xs)<=2^field_width xs) by (unfold field_width;apply Nat.log2_up_le_pow2;lia).
  lia.
Qed.

Lemma pair_value_exact xs a b : In a xs -> In b xs ->
  (value (pair_word (field_width xs)) a = value (pair_word (field_width xs)) b <-> a=b).
Proof.
  intros A B;split;[|congruence].
  destruct (field_fits _ _ A) as [L R], (field_fits _ _ B) as [L' R'].
  rewrite !pair_word_value by assumption.
  destruct a as [a c], b as [b d];cbn [fst snd] in *;intro E.
  assert (a=b).
  { destruct (Nat.lt_trichotomy a b) as [N|[N|N]];auto;exfalso.
    - assert (H: 2^field_width xs*(S a)<=2^field_width xs*b)
        by (apply Nat.mul_le_mono_l;lia). rewrite Nat.mul_succ_r in H;lia.
    - assert (H: 2^field_width xs*(S b)<=2^field_width xs*a)
        by (apply Nat.mul_le_mono_l;lia). rewrite Nat.mul_succ_r in H;lia. }
  subst; f_equal;lia.
Qed.

Definition ordered_pairs xs :=
  sorted_values (pair_word (field_width xs)) (2*field_width xs) xs.
Definition ordered_codes xs :=
  map (value (pair_word (field_width xs))) (ordered_pairs xs).
Definition rank_table xs := scan_groups 0 (ordered_codes xs).
Definition radix_pair_rank xs a :=
  lookup_rank (value (pair_word (field_width xs)) a) (rank_table xs).

Lemma codes_ordered xs : StronglySorted Nat.le (ordered_codes xs).
Proof.
  unfold ordered_codes,ordered_pairs;rewrite numeric_values;apply radix_sorted.
  apply Forall_forall;intros n M;apply in_map_iff in M as [p [<- M]].
  unfold value. pose proof (word_range (pair_word (field_width xs) p)) as R.
  unfold pair_word in R;rewrite length_app,!digits_length in R.
  now replace (2*field_width xs) with (field_width xs+field_width xs) by lia.
Qed.

Lemma rank_table_entry xs a : In a xs ->
  In (value (pair_word (field_width xs)) a, radix_pair_rank xs a) (rank_table xs).
Proof.
  intros A;apply lookup_in;unfold rank_table;rewrite scan_keys;apply in_map.
  eapply Permutation_in; [apply sorted_permutation|exact A].
Qed.

Theorem radix_pair_rank_exact : forall xs a b, In a xs -> In b xs -> (radix_pair_rank xs a=radix_pair_rank xs b <-> a=b).
Proof.
  intros xs a b A B;pose proof (rank_table_entry _ _ A) as L;
  pose proof (rank_table_entry _ _ B) as R.
  rewrite <- (pair_value_exact _ _ _ A B).
  eapply scan_groups_exact; [apply codes_ordered|exact L|exact R].
Qed.

Theorem radix_pair_rank_bound xs a : In a xs -> radix_pair_rank xs a < length xs.
Proof.
  intro A;pose proof (rank_table_entry _ _ A) as L.
  pose proof (scan_bounds _ _ _ _ L) as B.
  unfold ordered_codes in B;rewrite length_map in B.
  pose proof (Permutation_length (sorted_permutation (pair_word (field_width xs)) (2*field_width xs) xs)).
  unfold ordered_pairs in B;lia.
Qed.

Print Assumptions scan_groups_exact.
Print Assumptions scanned_prefix.
Print Assumptions rope_scan.
Print Assumptions scan_visits.
Print Assumptions radix_pair_rank_exact.
Print Assumptions radix_pair_rank_bound.
