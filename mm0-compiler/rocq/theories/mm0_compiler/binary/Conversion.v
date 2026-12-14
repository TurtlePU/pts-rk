From Stdlib Require Import Lists.List NArith.NArith micromega.Lia Arith.PeanoNat.
From PTSrk.MM0Compiler.Binary Require Import Raw.
From PTSrk.MM0Compiler.Binary Require Emit Depth RawRules.
Import ListNotations.

Fixpoint closed t := match t with param _ => false | node _ xs => forallb closed xs end.

Lemma expression_written : forall t, closed t = true -> forall s, exists next, Emit.expression t s = Some next.
Proof.
  fix IH 1. destruct t as [i|id xs]; [discriminate|]. cbn [closed]; intro C; intro s.
  cbn [Emit.expression]. destruct (Emit.lookup _ _ _) as [slot|]; [eauto|].
  assert (W : exists next,
    (fix children (xs : list term) (s : Emit.script) :=
      match xs with [] => Some s | x::rest => match Emit.expression x s with
      | Some t => children rest t | None => None end end) xs s = Some next).
  { revert C s; induction xs as [|x xs rest]; intros C s; [eauto|].
    apply Bool.andb_true_iff in C as [Cx Cs]. cbn.
    destruct (IH x Cx s) as [s' H]; rewrite H; apply rest; exact Cs. }
  destruct W as [s' ->]; eauto.
Qed.

(** Delta normal forms for the transparent, nonbinding physical symbols.
    An expansion appearing at Unfold must itself be a ground expression. *)
Inductive normal : term -> term -> Prop :=
| expand t u nf : Depth.unfold_head t = Some u -> closed u = true -> normal u nf -> normal t nf
| builtin id xs ys : RawRules.definition id = None ->
    Forall2 normal xs ys -> normal (node id xs) (node id ys).

Lemma normal_expand t u nf : normal t nf -> Depth.unfold_head t = Some u ->
  closed u = true /\ normal u nf.
Proof.
  intros H E; inversion H; subst; [replace u with u0 by congruence; auto|].
  cbn [Depth.unfold_head] in E. rewrite H0 in E; discriminate.
Qed.

Lemma normal_builtin t nf : normal t nf -> Depth.unfold_head t = None ->
  exists id xs ys, t = node id xs /\ nf = node id ys /\ Forall2 normal xs ys.
Proof. intros H E; inversion H; subst; [congruence|eauto 8]. Qed.

Theorem common_normal : forall fuel x y nf s,
  Emit.bound x y <= fuel -> normal x nf -> normal y nf ->
  exists next, Emit.convert fuel x y s = Some next.
Proof.
  induction fuel as [|k IH]; intros x y nf s K Nx Ny.
  - unfold Emit.bound in K; pose proof (Depth.positive x); lia.
  - cbn [Emit.convert]. destruct (Raw.equal x y); [eauto|].
    destruct (Depth.unfold_head x) as [u|] eqn:X.
    + destruct (normal_expand _ _ _ Nx X) as [C N].
      destruct (expression_written _ C s) as [s' ->]. apply (IH _ _ nf); auto.
      unfold Emit.bound in *; pose proof (Depth.unfolding _ _ X); lia.
    + destruct (Depth.unfold_head y) as [u|] eqn:Y.
      * destruct (normal_expand _ _ _ Ny Y) as [C N].
        destruct (expression_written _ C (Emit.emit 25 0 s)) as [s' ->]. apply (IH _ _ nf); auto.
        unfold Emit.bound in *; pose proof (Depth.unfolding _ _ Y); lia.
      * destruct (normal_builtin _ _ Nx X) as [id [xs [zs [-> [-> Hx]]]]].
        destruct (normal_builtin _ _ Ny Y) as [tag [ys [ws [-> [E Hy]]]]].
        injection E as <- <-. rewrite N.eqb_refl.
        assert (small : forall a b, In a xs -> In b ys -> Emit.bound a b <= k).
        { intros a b A B. pose proof (Depth.child id xs _ A); pose proof (Depth.child id ys _ B).
          unfold Emit.bound in *; lia. }
        clear X Y Nx Ny K. generalize (Emit.emit 26 0 s); clear s.
        revert ys Hy small. induction Hx as [|a z xs zs Az Ax rest];
          intros ys Hy small s; inversion Hy as [|b t bs ts Bz By]; subst; cbn [Emit.pairwise]; [eauto|].
        destruct (IH a b z s (small _ _ (or_introl eq_refl) (or_introl eq_refl)) Az Bz) as [s' ->].
        apply rest with (ys:=bs); auto. intros; apply small; now right.
Qed.

Print Assumptions expression_written.
Print Assumptions common_normal.
