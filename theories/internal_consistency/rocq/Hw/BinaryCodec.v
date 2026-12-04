(* Version-one binary foundation.  All parsers are total, all fields are
   self-delimiting, and the positive code retains a leading-one sentinel. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith PArith.PArith Lia.
Import ListNotations.
Set Implicit Arguments.

Inductive code_tree : Set :=
| Atom : nat -> code_tree
| Fork : code_tree -> code_tree -> code_tree.

Fixpoint tree_nodes (t : code_tree) : nat :=
  match t with Atom _ => 1 | Fork a b => S (tree_nodes a + tree_nodes b) end.

Fixpoint pos_bits (p : positive) : list bool :=
  match p with
  | xH => [false]
  | xO q => true :: false :: pos_bits q
  | xI q => true :: true :: pos_bits q
  end.

Fixpoint parse_pos (bs : list bool) : option (positive * list bool) :=
  match bs with
  | false :: rest => Some (xH, rest)
  | true :: b :: rest =>
      match parse_pos rest with
      | Some (p, suffix) => Some ((if b then xI p else xO p), suffix)
      | None => None
      end
  | _ => None
  end.

Lemma pos_parse_encode p suffix :
  parse_pos (pos_bits p ++ suffix) = Some (p, suffix).
Proof. induction p; cbn; rewrite ?IHp; reflexivity. Qed.

Lemma pos_parse_sound bs p suffix :
  parse_pos bs = Some (p, suffix) -> bs = pos_bits p ++ suffix.
Proof.
  revert bs p suffix. fix IH 1. intros bs p suffix.
  destruct bs as [|b bs]; [discriminate|]. destruct b.
  - destruct bs as [|b bs]; [discriminate|]. cbn.
    destruct (parse_pos bs) as [[q tail]|] eqn:E; [|discriminate].
    specialize (IH bs q tail E). destruct b; intro H; inversion H; subst;
      reflexivity.
  - cbn. intro H. inversion H; subst. reflexivity.
Qed.

Definition nat_bits (n : nat) : list bool :=
  match N.of_nat n with N0 => [false] | Npos p => true :: pos_bits p end.

Definition parse_nat (bs : list bool) : option (nat * list bool) :=
  match bs with
  | false :: rest => Some (0, rest)
  | true :: rest =>
      match parse_pos rest with
      | Some (p, suffix) => Some (Pos.to_nat p, suffix)
      | None => None
      end
  | [] => None
  end.

Lemma nat_parse_encode n suffix :
  parse_nat (nat_bits n ++ suffix) = Some (n, suffix).
Proof.
  unfold nat_bits. destruct (N.of_nat n) as [|p] eqn:E; cbn.
  - pose proof (Nat2N.id n) as H. rewrite E in H. cbn in H. now subst.
  - rewrite pos_parse_encode. pose proof (Nat2N.id n) as H.
    rewrite E in H. cbn in H. now subst.
Qed.

Lemma nat_parse_sound bs n suffix :
  parse_nat bs = Some (n, suffix) -> bs = nat_bits n ++ suffix.
Proof.
  destruct bs as [|b bs]; [discriminate|]. destruct b; cbn.
  - destruct (parse_pos bs) as [[p tail]|] eqn:E; [|discriminate].
    intro H; inversion H; subst.
    unfold nat_bits. pose proof (N2Nat.id (Npos p)) as Hp.
    change (N.of_nat (Pos.to_nat p) = Npos p) in Hp.
    rewrite Hp. cbn. now rewrite (@pos_parse_sound bs p suffix E).
  - intro H; inversion H; subst. reflexivity.
Qed.

Lemma nat_bits_nonempty n : nat_bits n <> [].
Proof. unfold nat_bits; destruct (N.of_nat n); discriminate. Qed.

Fixpoint tree_bits (t : code_tree) : list bool :=
  match t with
  | Atom n => false :: nat_bits n
  | Fork a b => true :: (tree_bits a ++ tree_bits b)
  end.

Fixpoint parse_tree (fuel : nat) (bs : list bool) : option (code_tree * list bool) :=
  match fuel with
  | 0 => None
  | S fuel' =>
      match bs with
      | [] => None
      | false :: rest =>
          match parse_nat rest with
          | Some (n, suffix) => Some (Atom n, suffix)
          | None => None
          end
      | true :: rest =>
          match parse_tree fuel' rest with
          | Some (a, middle) =>
              match parse_tree fuel' middle with
              | Some (b, suffix) => Some (Fork a b, suffix)
              | None => None
              end
          | None => None
          end
      end
  end.

Lemma parse_tree_encode t fuel suffix :
  tree_nodes t <= fuel ->
  parse_tree fuel (tree_bits t ++ suffix) = Some (t, suffix).
Proof.
  revert fuel suffix. induction t as [n|a IHa b IHb]; intros [|fuel] suffix H;
    cbn [tree_nodes] in H; try lia.
  - cbn [tree_bits parse_tree app]. now rewrite nat_parse_encode.
  - cbn [tree_bits parse_tree app]. rewrite <- app_assoc.
    rewrite IHa by lia. rewrite IHb by lia. reflexivity.
Qed.

Lemma parse_tree_sound fuel bs t suffix :
  parse_tree fuel bs = Some (t, suffix) -> bs = tree_bits t ++ suffix.
Proof.
  revert bs t suffix. induction fuel as [|fuel IH]; intros bs t suffix; [discriminate|].
  destruct bs as [|b bs]; [discriminate|]. destruct b; cbn [parse_tree].
  - destruct (parse_tree fuel bs) as [[a middle]|] eqn:Ea; [|discriminate].
    destruct (parse_tree fuel middle) as [[c tail]|] eqn:Eb; [|discriminate].
    intro H; inversion H; subst. cbn [tree_bits].
    rewrite (IH bs a middle Ea), (IH middle c suffix Eb), app_assoc. reflexivity.
  - destruct (parse_nat bs) as [[n tail]|] eqn:E; [|discriminate].
    intro H; inversion H; subst. cbn [tree_bits]. now rewrite (@nat_parse_sound bs n suffix E).
Qed.

Lemma tree_nodes_le_bits t : tree_nodes t <= length (tree_bits t).
Proof.
  induction t; cbn [tree_nodes tree_bits length]; [lia|].
  rewrite length_app. lia.
Qed.

Lemma tree_nodes_positive t : 0 < tree_nodes t.
Proof. destruct t; cbn; lia. Qed.

Definition decode_tree (bs : list bool) : option code_tree :=
  match parse_tree (length bs) bs with
  | Some (t, []) => Some t
  | _ => None
  end.

Theorem tree_decode_encode t : decode_tree (tree_bits t) = Some t.
Proof.
  unfold decode_tree.
  pose proof (parse_tree_encode t (fuel := length (tree_bits t)) [] (tree_nodes_le_bits t)) as H.
  rewrite app_nil_r in H. now rewrite H.
Qed.

Theorem tree_decode_sound bs t : decode_tree bs = Some t -> bs = tree_bits t.
Proof.
  unfold decode_tree. destruct (parse_tree (length bs) bs) as [[u suffix]|] eqn:E;
    [|discriminate]. destruct suffix; [|discriminate].
  intro H; inversion H; subst. apply parse_tree_sound in E. now rewrite app_nil_r in E.
Qed.

Theorem tree_decode_iff bs t : decode_tree bs = Some t <-> bs = tree_bits t.
Proof. split; [apply tree_decode_sound|intro H; subst; apply tree_decode_encode]. Qed.

Theorem tree_bits_injective t u : tree_bits t = tree_bits u -> t = u.
Proof.
  intro H. apply (f_equal decode_tree) in H. rewrite !tree_decode_encode in H.
  now inversion H.
Qed.

Theorem tree_bits_prefix_unique t u left right :
  tree_bits t ++ left = tree_bits u ++ right -> t = u /\ left = right.
Proof.
  intro H. pose proof (parse_tree_encode t (fuel := tree_nodes t + tree_nodes u) left) as Ht.
  pose proof (parse_tree_encode u (fuel := tree_nodes t + tree_nodes u) right) as Hu.
  assert (Lt : tree_nodes t <= tree_nodes t + tree_nodes u) by lia.
  assert (Lu : tree_nodes u <= tree_nodes t + tree_nodes u) by lia.
  specialize (Ht Lt). specialize (Hu Lu). rewrite H in Ht.
  rewrite Hu in Ht. inversion Ht; auto.
Qed.

Corollary tree_bits_prefix_free t u suffix :
  tree_bits t ++ suffix = tree_bits u -> t = u /\ suffix = [].
Proof.
  intro H. apply tree_bits_prefix_unique. now rewrite app_nil_r.
Qed.

(* Ordinary binary numeral with a leading-one sentinel.  Thus leading zero
   payload bits are retained and the empty payload has numerical code one. *)
Definition push_bit (p : positive) (b : bool) : positive := if b then xI p else xO p.
Definition bits_code (bs : list bool) : positive := fold_left push_bit bs xH.
Fixpoint code_bits (p : positive) : list bool :=
  match p with
  | xH => []
  | xO q => code_bits q ++ [false]
  | xI q => code_bits q ++ [true]
  end.

Lemma code_bits_fold bs p :
  code_bits (fold_left push_bit bs p) = code_bits p ++ bs.
Proof.
  revert p. induction bs as [|b bs IH]; intro p; cbn [fold_left]; [now rewrite app_nil_r|].
  rewrite IH. destruct b; cbn [push_bit code_bits]; now rewrite <- app_assoc.
Qed.

Theorem code_bits_bits_code bs : code_bits (bits_code bs) = bs.
Proof. unfold bits_code. rewrite code_bits_fold. reflexivity. Qed.

Lemma bits_code_snoc bs b : bits_code (bs ++ [b]) = push_bit (bits_code bs) b.
Proof. unfold bits_code. rewrite fold_left_app. reflexivity. Qed.

Theorem bits_code_code_bits p : bits_code (code_bits p) = p.
Proof. induction p; cbn [code_bits]; rewrite ?bits_code_snoc, ?IHp; reflexivity. Qed.

Theorem bits_code_injective bs cs : bits_code bs = bits_code cs -> bs = cs.
Proof.
  intro H. apply (f_equal code_bits) in H. now rewrite !code_bits_bits_code in H.
Qed.

Lemma fold_binary_bounds bs p :
  2 ^ length bs * Pos.to_nat p <= Pos.to_nat (fold_left push_bit bs p) <
  2 ^ length bs * (Pos.to_nat p + 1).
Proof.
  revert p. induction bs as [|b bs IH]; intro p.
  - cbn. lia.
  - cbn [length fold_left Nat.pow]. specialize (IH (push_bit p b)).
    destruct b; cbn [push_bit] in IH |- *;
      rewrite ?Pos2Nat.inj_xI, ?Pos2Nat.inj_xO in IH; nia.
Qed.

Theorem bits_code_bounds bs :
  2 ^ length bs <= Pos.to_nat (bits_code bs) < 2 ^ S (length bs).
Proof.
  unfold bits_code. pose proof (fold_binary_bounds bs xH) as H.
  cbn [Pos.to_nat Nat.pow] in H |- *. nia.
Qed.

Lemma pow2_ge_succ n : S n <= 2 ^ n.
Proof. induction n; cbn [Nat.pow]; lia. Qed.

Lemma pow2_ge_twice n : 0 < n -> 2 * n <= 2 ^ n.
Proof.
  induction n as [|n IH]; intro H; [lia|]. destruct n as [|n]; [cbn; lia|].
  specialize (IH ltac:(lia)). cbn [Nat.pow] in *. nia.
Qed.

Theorem bits_code_twice_length bs :
  0 < length bs -> 2 * length bs <= Pos.to_nat (bits_code bs).
Proof.
  intro H. pose proof (pow2_ge_twice H).
  pose proof (bits_code_bounds bs). lia.
Qed.

Definition tree_code (t : code_tree) : positive := bits_code (tree_bits t).
Definition decode_code (p : positive) : option code_tree := decode_tree (code_bits p).

Theorem tree_code_roundtrip t : decode_code (tree_code t) = Some t.
Proof. unfold decode_code, tree_code. rewrite code_bits_bits_code. apply tree_decode_encode. Qed.

Theorem tree_code_injective t u : tree_code t = tree_code u -> t = u.
Proof. unfold tree_code. intro H. apply bits_code_injective in H. now apply tree_bits_injective. Qed.

Theorem tree_code_twice_nodes t : 2 * tree_nodes t <= Pos.to_nat (tree_code t).
Proof.
  unfold tree_code. pose proof (tree_nodes_le_bits t).
  pose proof (tree_nodes_positive t).
  pose proof (@bits_code_twice_length (tree_bits t) ltac:(lia)). lia.
Qed.

Fixpoint positive_digits (p : positive) : nat :=
  match p with xH => 1 | xO q | xI q => S (positive_digits q) end.

Lemma positive_digits_positive p : 0 < positive_digits p.
Proof. destruct p; cbn; lia. Qed.

Lemma pos_bits_length p : length (pos_bits p) = 2 * positive_digits p - 1.
Proof.
  induction p; cbn [pos_bits positive_digits length];
    try pose proof (positive_digits_positive p); lia.
Qed.

Theorem nat_bits_length n :
  length (nat_bits n) =
    match N.of_nat n with N0 => 1 | Npos p => 2 * positive_digits p end.
Proof.
  unfold nat_bits. destruct (N.of_nat n); [reflexivity|].
  cbn [length]. rewrite pos_bits_length. pose proof (positive_digits_positive p). lia.
Qed.

Lemma pos_lt_pow_bits p : Pos.to_nat p < 2 ^ length (pos_bits p).
Proof.
  induction p; cbn [pos_bits length Nat.pow];
    rewrite ?Pos2Nat.inj_xI, ?Pos2Nat.inj_xO; nia.
Qed.

Theorem nat_lt_pow_bits n : n < 2 ^ length (nat_bits n).
Proof.
  unfold nat_bits. pose proof (Nat2N.id n) as H.
  destruct (N.of_nat n) as [|p] eqn:E; cbn [N.to_nat] in H.
  - cbn. lia.
  - cbn [length Nat.pow]. pose proof (pos_lt_pow_bits p). nia.
Qed.

Lemma positive_digits_le_value p : positive_digits p <= Pos.to_nat p.
Proof.
  induction p; cbn [positive_digits];
    rewrite ?Pos2Nat.inj_xI, ?Pos2Nat.inj_xO;
    try pose proof (Pos2Nat.is_pos p); lia.
Qed.

Theorem nat_bits_length_bound n : length (nat_bits n) <= 2 * (n + 1).
Proof.
  rewrite nat_bits_length. pose proof (Nat2N.id n) as H.
  destruct (N.of_nat n) as [|p] eqn:E; cbn [N.to_nat] in H; [lia|].
  pose proof (positive_digits_le_value p). nia.
Qed.

Fixpoint tree_max_atom (t : code_tree) : nat :=
  match t with
  | Atom n => n
  | Fork a b => Nat.max (tree_max_atom a) (tree_max_atom b)
  end.

Theorem tree_max_atom_bound t : tree_max_atom t < 2 ^ length (tree_bits t).
Proof.
  induction t as [n|a IHa b IHb]; cbn [tree_max_atom tree_bits length].
  - pose proof (nat_lt_pow_bits n). cbn [Nat.pow]. nia.
  - rewrite length_app. cbn [Nat.pow]. rewrite Nat.pow_add_r.
    pose proof (pow2_ge_succ (length (tree_bits a))).
    pose proof (pow2_ge_succ (length (tree_bits b))).
    apply Nat.max_lub_lt; nia.
Qed.

Theorem tree_code_atom_bound t : tree_max_atom t < Pos.to_nat (tree_code t).
Proof.
  unfold tree_code. pose proof (tree_max_atom_bound t).
  pose proof (bits_code_bounds (tree_bits t)). lia.
Qed.

Theorem tree_bits_length_bound t :
  length (tree_bits t) <= (3 + 2 * tree_max_atom t) * tree_nodes t.
Proof.
  induction t as [n|a IHa b IHb]; cbn [tree_bits length tree_nodes tree_max_atom].
  - pose proof (nat_bits_length_bound n). lia.
  - rewrite length_app.
    pose proof (Nat.le_max_l (tree_max_atom a) (tree_max_atom b)).
    pose proof (Nat.le_max_r (tree_max_atom a) (tree_max_atom b)). nia.
Qed.

Theorem tree_decode_trailing t suffix : suffix <> [] ->
  decode_tree (tree_bits t ++ suffix) = None.
Proof.
  intro H. destruct (decode_tree (tree_bits t ++ suffix)) as [u|] eqn:E; [|reflexivity].
  apply tree_decode_sound in E. apply tree_bits_prefix_free in E as [_ E]. contradiction.
Qed.

Theorem tree_decode_truncated t prefix suffix :
  tree_bits t = prefix ++ suffix -> suffix <> [] -> decode_tree prefix = None.
Proof.
  intros H Hne. destruct (decode_tree prefix) as [u|] eqn:E; [|reflexivity].
  apply tree_decode_sound in E. rewrite E in H. symmetry in H.
  apply tree_bits_prefix_free in H as [_ H]. contradiction.
Qed.

Theorem tree_code_decode_sound p t : decode_code p = Some t -> p = tree_code t.
Proof.
  unfold decode_code, tree_code. intro H. apply tree_decode_sound in H.
  apply (f_equal bits_code) in H. now rewrite bits_code_code_bits in H.
Qed.

Theorem tree_code_decode_iff p t : decode_code p = Some t <-> p = tree_code t.
Proof. split; [apply tree_code_decode_sound|intro H; subst; apply tree_code_roundtrip]. Qed.

Print Assumptions nat_parse_encode.
Print Assumptions nat_parse_sound.
Print Assumptions tree_decode_encode.
Print Assumptions tree_decode_sound.
Print Assumptions tree_bits_prefix_free.
Print Assumptions code_bits_bits_code.
Print Assumptions bits_code_code_bits.
Print Assumptions bits_code_bounds.
Print Assumptions tree_code_twice_nodes.
Print Assumptions nat_lt_pow_bits.
Print Assumptions tree_code_atom_bound.
Print Assumptions tree_bits_length_bound.
Print Assumptions tree_decode_truncated.
