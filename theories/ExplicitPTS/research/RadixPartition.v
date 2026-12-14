From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
Import ListNotations.
Set Implicit Arguments.

(** Every internal fork has two nonempty children. The empty sequence
    is represented by [None] only at the sequence boundary. *)
Inductive rope (A : Type) : Type :=
| Leaf (a : A)
| Fork (l r : rope A).

Arguments Leaf {A} a.
Arguments Fork {A} l r.

Fixpoint height {A} (t : rope A) : nat :=
  match t with Leaf _ => 0 | Fork l r => S (Nat.max (height l) (height r)) end.

Fixpoint leaves {A} (t : rope A) : nat :=
  match t with Leaf _ => 1 | Fork l r => leaves l + leaves r end.

Fixpoint nodes {A} (t : rope A) : nat :=
  match t with Leaf _ => 1 | Fork l r => S (nodes l + nodes r) end.

Fixpoint seq_of {A} (t : rope A) : list A :=
  match t with Leaf x => [x] | Fork l r => seq_of l ++ seq_of r end.

Definition opt_contents {A} (t : option (rope A)) : list A :=
  match t with None => [] | Some s => seq_of s end.
Definition opt_height {A} (t : option (rope A)) : nat :=
  match t with None => 0 | Some s => height s end.
Definition opt_leaves {A} (t : option (rope A)) : nat :=
  match t with None => 0 | Some s => leaves s end.

Definition append {A} (l r : option (rope A)) : option (rope A) :=
  match l, r with
  | None, _ => r
  | _, None => l
  | Some a, Some b => Some (Fork a b)
  end.

Fixpoint split_map {A B} (inspect : A -> bool * B) (t : rope A)
  : option (rope B) * option (rope B) :=
  match t with
  | Leaf a => let '(bit,b) := inspect a in
              if bit then (None, Some (Leaf b)) else (Some (Leaf b), None)
  | Fork l r => let '(l0,l1) := split_map inspect l in
                let '(r0,r1) := split_map inspect r in
                (append l0 r0, append l1 r1)
  end.

Definition pass_map {A B} (inspect : A -> bool * B) (t : option (rope A))
  : option (rope B) :=
  match t with
  | None => None
  | Some s => let '(zero,one) := split_map inspect s in append zero one
  end.

Definition partition {A} (bit : A -> bool) := split_map (fun x => (bit x,x)).
Definition radix_pass {A} (bit : A -> bool) := pass_map (fun x => (bit x,x)).

(** A cursor is a private least-significant-bit-first key and a payload.
    Popping an exhausted cursor supplies a leading zero. *)
Definition pop_bit {A} (record : list bool * A) : bool * (list bool * A) :=
  let '(key,value) := record in
  match key with
  | [] => (false, ([],value))
  | bit::tail => (bit, (tail,value))
  end.

Theorem rope_nodes {A} (t : rope A) : nodes t + 1 = 2 * leaves t.
Proof. induction t; cbn; lia. Qed.

Lemma seq_length {A} (t : rope A) : length (seq_of t) = leaves t.
Proof. induction t; cbn; rewrite ?length_app; congruence. Qed.

Lemma opt_length {A} (t : option (rope A)) :
  length (opt_contents t) = opt_leaves t.
Proof. destruct t; [apply seq_length|reflexivity]. Qed.

Lemma append_contents {A} (l r : option (rope A)) :
  opt_contents (append l r) = opt_contents l ++ opt_contents r.
Proof. destruct l,r; cbn; now rewrite ?app_nil_r. Qed.

Lemma append_leaves {A} (l r : option (rope A)) :
  opt_leaves (append l r) = opt_leaves l + opt_leaves r.
Proof. destruct l,r; cbn; lia. Qed.

Lemma append_height {A} (l r : option (rope A)) :
  opt_height (append l r) <= S (Nat.max (opt_height l) (opt_height r)).
Proof. destruct l,r; cbn; lia. Qed.

Definition selected {A B} (inspect : A -> bool * B) (b : bool) (xs : list A) :=
  map (fun x => snd (inspect x))
      (filter (fun x => Bool.eqb (fst (inspect x)) b) xs).

Lemma selected_app {A B} (inspect : A -> bool * B) b xs ys :
  selected inspect b (xs++ys) = selected inspect b xs ++ selected inspect b ys.
Proof. unfold selected; now rewrite filter_app,map_app. Qed.

Theorem split_map_contents {A B} (inspect : A -> bool * B) (t : rope A) :
  let '(zero,one) := split_map inspect t in
  opt_contents zero = selected inspect false (seq_of t) /\
  opt_contents one = selected inspect true (seq_of t).
Proof.
  induction t as [a|l Il r Ir].
  - cbn [split_map seq_of]; unfold selected; cbn [filter].
    destruct (inspect a) as [[] b] eqn:E; cbn; rewrite ?E; split;reflexivity.
  - cbn [split_map seq_of].
    destruct (split_map inspect l) as [l0 l1]; destruct (split_map inspect r) as [r0 r1].
    destruct Il as [L0 L1], Ir as [R0 R1]; rewrite !append_contents, !selected_app.
    split; congruence.
Qed.

Theorem split_map_height {A B} (inspect : A -> bool * B) (t : rope A) :
  let '(zero,one) := split_map inspect t in
  opt_height zero <= height t /\ opt_height one <= height t.
Proof.
  induction t as [a|l Il r Ir].
  - cbn [split_map height]; destruct (inspect a) as [[] b]; cbn; lia.
  - cbn [split_map height].
    destruct (split_map inspect l) as [l0 l1]; destruct (split_map inspect r) as [r0 r1].
    destruct Il as [L0 L1], Ir as [R0 R1]. split; eapply Nat.le_trans;
      [apply append_height|apply le_n_S, Nat.max_le_compat; assumption|apply append_height|
       apply le_n_S, Nat.max_le_compat; assumption].
Qed.

Theorem split_map_leaves {A B} (inspect : A -> bool * B) (t : rope A) :
  let '(zero,one) := split_map inspect t in
  opt_leaves zero + opt_leaves one = leaves t.
Proof.
  induction t as [a|l Il r Ir].
  - cbn [split_map leaves]; destruct (inspect a) as [[] b]; reflexivity.
  - cbn [split_map leaves].
    destruct (split_map inspect l) as [l0 l1]; destruct (split_map inspect r) as [r0 r1].
    rewrite !append_leaves; lia.
Qed.

Theorem pass_map_contents {A B} (inspect : A -> bool * B) (t : option (rope A)) :
  opt_contents (pass_map inspect t) =
    selected inspect false (opt_contents t) ++ selected inspect true (opt_contents t).
Proof.
  destruct t as [t|]; [|reflexivity]. cbn [pass_map opt_contents].
  pose proof (split_map_contents inspect t) as E.
  destruct (split_map inspect t) as [zero one]; destruct E as [Z O].
  rewrite append_contents,Z,O; reflexivity.
Qed.

Theorem pass_map_height {A B} (inspect : A -> bool * B) (t : option (rope A)) :
  opt_height (pass_map inspect t) <= S (opt_height t).
Proof.
  destruct t as [t|]; [|cbn;lia]. cbn [pass_map opt_height].
  pose proof (split_map_height inspect t) as E.
  destruct (split_map inspect t) as [zero one]; destruct E as [Z O].
  eapply Nat.le_trans; [apply append_height|apply le_n_S, Nat.max_lub;assumption].
Qed.

Theorem pass_map_leaves {A B} (inspect : A -> bool * B) (t : option (rope A)) :
  opt_leaves (pass_map inspect t) = opt_leaves t.
Proof.
  destruct t as [t|]; [|reflexivity]. cbn [pass_map opt_leaves].
  pose proof (split_map_leaves inspect t) as E.
  destruct (split_map inspect t) as [zero one]; now rewrite append_leaves.
Qed.

Print Assumptions rope_nodes.
Print Assumptions split_map_contents.
Print Assumptions split_map_height.
Print Assumptions split_map_leaves.
Print Assumptions pass_map_contents.
Print Assumptions pass_map_height.
Print Assumptions pass_map_leaves.
