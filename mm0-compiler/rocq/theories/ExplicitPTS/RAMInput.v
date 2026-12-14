From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.ExplicitPTS Require Import Framing.
Import ListNotations.

(** The right-to-left pass constructs a node after all its children have
    been placed on the stack. Each stack entry and each field is a node
    address in an array implementation. The largest record has four children. *)
Inductive node :=
| leaf (t : tag)
| unary (t : tag) (a : node)
| binary (t : tag) (a b : node)
| ternary (t : tag) (a b c : node)
| quaternary (t : tag) (a b c d : node).

Fixpoint spell (x : node) (suffix : list (option tag)) :=
  match x with
  | leaf t => Some t :: suffix
  | unary t a => Some t :: spell a suffix
  | binary t a b => Some t :: spell a (spell b suffix)
  | ternary t a b c => Some t :: spell a (spell b (spell c suffix))
  | quaternary t a b c d => Some t :: spell a (spell b (spell c (spell d suffix)))
  end.

Definition assemble t (s : list node) :=
  match snd (layout t),s with
  | [],_ => Some (leaf t :: s)
  | [_],a::rest => Some (unary t a :: rest)
  | [_;_],a::b::rest => Some (binary t a b :: rest)
  | [_;_;_],a::b::c::rest => Some (ternary t a b c :: rest)
  | [_;_;_;_],a::b::c::d::rest => Some (quaternary t a b c d :: rest)
  | _,_ => None
  end.

Definition push (ot : option tag) (s : option (list node)) :=
  match ot,s with Some t,Some rest => assemble t rest | _,_ => None end.

Definition spell_stack := fold_right spell ([] : list (option tag)).
Lemma assemble_spells t s out : assemble t s = Some out ->
  spell_stack out = Some t :: spell_stack s.
Proof.
  destruct t; repeat match goal with
    | |- context[assemble ?t ?s] => progress cbn [assemble layout snd]
    | |- context[match ?s with nil => _ | _ :: _ => _ end] => destruct s
    end; intros H; inversion H; reflexivity.
Qed.

Lemma read_spells xs : forall out, fold_right push (Some []) xs = Some out ->
  spell_stack out = xs.
Proof.
  induction xs as [|[t|] xs IH]; intros out H; cbn in H.
  - now inversion H.
  - destruct (fold_right push (Some []) xs) as [s|] eqn:E; try discriminate.
    rewrite (assemble_spells _ _ _ H); f_equal; apply IH; reflexivity.
  - discriminate.
Qed.

Fixpoint arities (x : node) : Prop :=
  match x with
  | leaf t => length (snd (layout t)) = 0
  | unary t a => length (snd (layout t)) = 1 /\ arities a
  | binary t a b => length (snd (layout t)) = 2 /\ arities a /\ arities b
  | ternary t a b c => length (snd (layout t)) = 3 /\ arities a /\ arities b /\ arities c
  | quaternary t a b c d => length (snd (layout t)) = 4 /\ arities a /\ arities b /\ arities c /\ arities d
  end.

Lemma read_written x : arities x -> forall suffix,
  fold_right push (Some []) (spell x suffix) =
    option_map (cons x) (fold_right push (Some []) suffix).
Proof.
  induction x; cbn [arities]; intros W suffix;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    cbn [spell fold_right];
    repeat match goal with
    | IH : arities ?a -> _, A : arities ?a |- _ => specialize (IH A)
    end; rewrite ?IHx, ?IHx1, ?IHx2, ?IHx3, ?IHx4;
    destruct (fold_right push (Some []) suffix); destruct t; simpl in *; first [reflexivity | congruence].
Qed.

Definition recover (xs : list record) :=
  match fold_right push (Some []) (map code xs) with
  | Some [x] => Some x | _ => None end.

Lemma recover_sound xs x : recover xs = Some x -> map code xs = spell x [].
Proof.
  unfold recover; destruct (fold_right push (Some []) (map code xs)) as [s|] eqn:H;
    [|discriminate].
  destruct s as [|y [|z s]]; try discriminate; intros E; inversion E; subst.
  symmetry; exact (read_spells _ _ H).
Qed.

Lemma recover_complete xs x : arities x -> map code xs = spell x [] ->
  recover xs = Some x.
Proof. unfold recover; intros W ->; now rewrite (read_written x W []). Qed.
