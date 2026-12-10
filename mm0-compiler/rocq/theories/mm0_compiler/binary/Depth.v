From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Arith.Compare_dec micromega.Lia.
From PTSrk.MM0Compiler.Binary Require Import Raw.
From PTSrk.MM0Compiler.Binary Require RawRules.
Import ListNotations.

(** Weight is counted along a single syntax path. Each physical definition's
    head outweighs the deepest path through its one-step template. *)
Definition head (id : N) : nat :=
  match id with
  | 9%N | 14%N => 3 | 10%N | 15%N => 5 | 11%N | 16%N => 7
  | 12%N | 17%N => 9 | 13%N => 13 | 18%N => 11
  | 25%N | 26%N | 27%N | 28%N | 29%N | 30%N => 64 | _ => 1 end.

Definition maximum := fold_right Nat.max 0.
Fixpoint weight t := match t with param _ => 1 | node id xs => head id + maximum (map weight xs) end.

Lemma positive_head id : 0 < head id.
Proof.
  unfold head; destruct id as [|p]; [lia|].
  repeat match goal with |- context [match ?p with xI _ => _ | _ => _ end] => destruct p end; lia.
Qed.

Lemma positive t : 0 < weight t.
Proof. destruct t; cbn [weight]; [lia|pose proof (positive_head id); lia]. Qed.

Lemma member_bound {A} (f : A -> nat) xs x : In x xs -> f x <= maximum (map f xs).
Proof. induction xs; cbn [map maximum fold_right In]; intros H; [contradiction|].
  destruct H as [<-|H]; [apply Nat.le_max_l|eapply Nat.le_trans; [apply IHxs; exact H | apply Nat.le_max_r]].
Qed.

Lemma child id xs x : In x xs -> weight x < weight (node id xs).
Proof. intro H; pose proof (member_bound weight xs _ H); pose proof (positive_head id); cbn [weight]; lia. Qed.

Lemma instantiate_bound env : forall t,
  weight (instantiate env t) <= weight t + maximum (map weight env).
Proof.
  fix IH 1. destruct t as [i|id xs].
  - cbn [instantiate]. destruct (lt_dec i (length env)).
    + pose proof (member_bound weight env (nth i env (param i)) (nth_In _ _ l)); cbn [weight]; lia.
    + rewrite nth_overflow by lia. cbn [weight]; lia.
  - cbn [instantiate weight]. rewrite map_map.
    assert (M : maximum (map (fun x => weight (instantiate env x)) xs) <=
                maximum (map weight xs) + maximum (map weight env)).
    { induction xs as [|x xs rest]; [cbn [map maximum fold_right]; lia|].
      cbn [map maximum fold_right]. specialize (IH x); lia. }
    lia.
Qed.

Lemma defined_weight id body : RawRules.definition id = Some body -> weight body < head id.
Proof.
  unfold RawRules.definition; destruct id as [|p]; [discriminate|].
  repeat match goal with |- context [match ?p with xI _ => _ | _ => _ end] => destruct p end;
    try discriminate; intros [= <-]; vm_compute; repeat constructor.
Qed.

Definition unfold_head t :=
  match t with node id xs => option_map (instantiate xs) (RawRules.definition id) | _ => None end.

Theorem unfolding t u : unfold_head t = Some u -> weight u < weight t.
Proof.
  destruct t as [i|id xs]; [discriminate|]. cbn [unfold_head].
  destruct (RawRules.definition id) as [body|] eqn:E; [|discriminate].
  intros [= <-]; pose proof (defined_weight _ _ E); pose proof (instantiate_bound xs body).
  cbn [weight]; lia.
Qed.

Print Assumptions unfolding.
