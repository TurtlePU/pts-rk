From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat micromega.Lia.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms.
From PTSrk.MM0Compiler.Binary Require Import Raw Conversion.
From PTSrk.MM0Compiler.Binary Require RawRules Emit Depth.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms.
Local Open Scope bool_scope.

Fixpoint replace (rho : nat -> term) t :=
  match t with param i => rho i | node id xs => node id (map (replace rho) xs) end.

Fixpoint scoped n t :=
  match t with param i => Nat.ltb i n | node _ xs => forallb (scoped n) xs end.

Lemma replacing_closed rho : (forall i, closed (rho i) = true) ->
  forall t, closed (replace rho t) = true.
Proof.
  intro H; fix IH 1. destruct t as [i|id xs]; [apply H|].
  cbn [replace closed]. induction xs; cbn; auto; now rewrite IH, IHxs.
Qed.

Lemma commute rho args : forall t, scoped (length args) t = true ->
  replace rho (instantiate args t) = instantiate (map (replace rho) args) t.
Proof.
  fix IH 1. destruct t as [i|id xs]; cbn [scoped replace instantiate].
  - intro H; apply Nat.ltb_lt in H.
    rewrite (@nth_indep term (map (replace rho) args) i (param i) (replace rho (param i)))
      by (rewrite length_map; exact H).
    now rewrite map_nth.
  - intro H; f_equal. rewrite !map_map.
    induction xs; [reflexivity|]. apply Bool.andb_true_iff in H as [Hx Hs].
    cbn [map]. f_equal; auto.
Qed.

(** A finite symbolic check with parameter leaves. It records that each
    unfolded definition has arguments for every parameter in its body. *)
Fixpoint recognizes fuel t nf :=
  match fuel with O => false | S k => match t with
  | param i => match nf with param j => Nat.eqb i j | _ => false end
  | node id xs => match RawRules.definition id with
    | Some body => scoped (length xs) body && recognizes k (instantiate xs body) nf
    | None => match nf with
      | node tag ys =>
        let fix children xs ys := match xs,ys with
        | [],[] => true | a::more,b::rest => recognizes k a b && children more rest
        | _,_ => false end in N.eqb id tag && children xs ys
      | _ => false end end end end.

Theorem instantiate_normal rho
  (ground : forall i, closed (rho i) = true) (canonical : forall i, normal (rho i) (rho i)) :
  forall k t nf, recognizes k t nf = true -> normal (replace rho t) (replace rho nf).
Proof.
  induction k as [|k IH]; intros [i|id xs] nf; cbn [recognizes]; try discriminate.
  - destruct nf as [j|]; [|discriminate]. intros E%Nat.eqb_eq; subst; apply canonical.
  - destruct (RawRules.definition id) as [body|] eqn:D.
    + intros [S H]%Bool.andb_true_iff. eapply expand with (u:=replace rho (instantiate xs body)).
      * cbn [replace Depth.unfold_head]; rewrite D, commute by exact S; reflexivity.
      * apply replacing_closed; exact ground.
      * now apply IH.
    + destruct nf as [i|tag ys]; [discriminate|].
      intros [T H]%Bool.andb_true_iff. apply N.eqb_eq in T; subst tag.
      cbn [replace]. apply builtin; auto.
      revert ys H; induction xs as [|x xs rest]; intros [|y ys] H; try discriminate; constructor.
      * apply IH; now apply Bool.andb_true_iff in H as [H _].
      * apply rest. now apply Bool.andb_true_iff in H as [_ H].
Qed.

Definition rule_ok name r :=
  let logical := axiom_rule name in
  let fix pairs xs ys := match xs,ys with
    | [],[] => true | x::rest,y::more => recognizes 64 x (Emit.raw_atom y) && pairs rest more
    | _,_ => false end in
  recognizes 64 (result r) (Emit.raw_atom (conclusion logical)) &&
  pairs (assumptions r) (premises logical).

Theorem all_normal_templates :
  Forall2 (fun n r => rule_ok n r = true) all_axioms RawRules.rules.
Proof. repeat constructor. Qed.

Print Assumptions instantiate_normal.
Print Assumptions all_normal_templates.
