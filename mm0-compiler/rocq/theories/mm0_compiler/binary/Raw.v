From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat.
Import ListNotations.

(** Physical syntax retains definition heads. A template parameter addresses
    the current declaration's actual arguments, in their original order. *)
Inductive term := param (i : nat) | node (id : N) (args : list term).
Fixpoint instantiate (env : list term) t :=
  match t with
  | param i => nth i env (param i)
  | node id xs => node id (map (instantiate env) xs)
  end.

Fixpoint equal t u : bool :=
  match t,u with
  | param i,param j => Nat.eqb i j
  | node id xs,node tag ys =>
    let fix same xs ys := match xs,ys with
        | [],[] => true | a::more,b::rest => andb (equal a b) (same more rest)
        | _,_ => false end in
    andb (N.eqb id tag) (same xs ys)
  | _,_ => false end.

Record rule := Rule { parameters : nat; assumptions : list term; result : term }.

Lemma equal_refl : forall t, equal t t = true.
Proof.
  fix IH 1. destruct t as [i|id xs]; cbn [equal].
  - apply Nat.eqb_refl.
  - rewrite N.eqb_refl. induction xs as [|x xs rest]; [reflexivity|].
    cbn; rewrite IH; exact rest.
Qed.

Lemma equal_sound : forall x y, equal x y = true -> x = y.
Proof.
  fix IH 1. destruct x as [i|a xs], y as [j|b ys]; cbn [equal]; try discriminate.
  - intro E; apply Nat.eqb_eq in E; congruence.
  - intros [E H]%Bool.andb_true_iff; apply N.eqb_eq in E; subst b.
    f_equal. revert ys H; induction xs as [|x xs rest]; intros [|y ys] H;
      cbn in H; try discriminate; auto.
    apply Bool.andb_true_iff in H as [Hx Hs]. f_equal; [apply IH|apply rest]; assumption.
Qed.
