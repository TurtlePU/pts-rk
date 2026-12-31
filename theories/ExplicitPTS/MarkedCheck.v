From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.PTS Require Import Syntax.
From PTSrk.ExplicitPTS Require Import Paths Projection ClosedTarget Intervals Streaming Checker.

Definition match_subst {n} (b : Term nat (S n)) (v T : Term nat n) :=
  fst (compare_stream (annotate 0 (prefix_tree v))
    (Cursor (annotate 0 (prefix_tree b)) 0 nil) (prefix (prefix_tree T))).
Lemma match_subst_spec {n} b v (T : Term nat n) :
  match_subst b v T = true <-> b ◁ v = T.
Proof.
  unfold match_subst; rewrite (proj1 (inline_comparison (prefix_tree b) (prefix_tree v) (prefix_tree T))),
    <- prefix_substitution; split; [apply prefix_injective | intros ->; reflexivity].
Qed.

Definition same_children {n m} (a : Term nat n) (b : Term nat m) p
    (x : Term nat n) (y : Term nat m)
    (test_l : nat -> Term nat n -> bool) (test_r : nat -> Term nat m -> bool) :=
  if p <? tokens a then same b y && test_l p x
  else same a x && test_r (p - tokens a) y.

(** Descend to the supplied mark, comparing each untouched sibling once.
    At the redex run the streaming comparison against the target interval. *)
Fixpoint match_mark {n} (s : Term nat n) (p : nat) (t : Term nat n) : bool :=
  match s with
  | app f a => match p with
    | 0 => match f with lam _ b => match_subst b a t | _ => false end
    | S q => match t with app x y => same_children f a q x y (match_mark f) (match_mark a)
                         | _ => false end end
  | Π a b => match p,t with S q, Π x y => same_children a b q x y (match_mark a) (match_mark b)
                              | _,_ => false end
  | lam a b => match p,t with S q,lam x y => same_children a b q x y (match_mark a) (match_mark b)
                              | _,_ => false end
  | _ => false end.

Lemma children_contract {n m k} (a : Term nat n) (b : Term nat m) p x y
    (build : Term nat n -> Term nat m -> Term nat k) l r :
  (forall p x, l p x = true <-> contract a p = Some x) ->
  (forall p y, r p y = true <-> contract b p = Some y) ->
  (forall a b x y, build a b = build x y -> a=x /\ b=y) ->
  (same_children a b p x y l r = true <->
   descend build a b (tokens a) p (contract a) (contract b) = Some (build x y)).
Proof.
  intros L R inj; unfold same_children, descend; destruct (p <? tokens a);
    rewrite andb_true_iff, same_spec, ?L, ?R.
  all: repeat match goal with |- context[option_map _ ?c] => destruct c eqn:?; simpl end;
    split; intro H; try discriminate; try solve [intuition congruence].
  all: injection H as H; apply inj in H; intuition congruence.
Qed.

Lemma wrong_head {L R O} (build : L -> R -> O) a b w p l r y :
  (forall x u, build x u <> y) -> descend build a b w p l r <> Some y.
Proof.
  unfold descend; intros N; destruct (p <? w); repeat match goal with
    | |- context[option_map _ ?q] => destruct q; simpl end; congruence.
Qed.

Theorem match_mark_spec {n} (s : Term nat n) : forall p t,
  match_mark s p t = true <-> marked p s t.
Proof.
  assert (reflect : forall n (s : Term nat n) p t, contract s p = Some t <-> marked p s t)
    by (split; auto using contract_sound, contract_complete).
  setoid_rewrite <- reflect; induction s as [n i|n a L b R|n i|n a L b R|n f L a R];
    intros [|p] t; cbn [match_mark contract]; try solve [intuition discriminate].
  all: try solve [destruct f; cbn; try (intuition discriminate);
    rewrite match_subst_spec; intuition congruence].
  all: destruct t; try solve [split; [discriminate | intro H; exfalso;
    revert H; apply wrong_head; intros; discriminate]].
  all: apply children_contract; auto; intros; split; congruence.
Qed.

Fixpoint checked_end {n} (t : Term nat n) xs :=
  match xs with nil => Some t
  | (p,u)::rest => if match_mark t p u then checked_end u rest else None end.
Lemma checked_end_agrees {n} xs : forall t : Term nat n, checked_end t xs = check_arrows t xs.
Proof.
  induction xs as [|[p u] xs IH]; intros t; simpl; auto; rewrite IH.
  destruct (match_mark t p u) eqn:M, (contract t p) as [v|] eqn:C; auto.
  - apply match_mark_spec, contract_complete in M; rewrite C in M; injection M as ->; rewrite (proj2 (same_spec _ _) eq_refl); auto.
  - apply match_mark_spec, contract_complete in M; congruence.
  - destruct (same v u) eqn:E; auto. apply same_spec in E; subst.
    apply contract_sound, match_mark_spec in C; congruence.
Qed.

Definition streaming_pair {n} (c : certificate n) (a b : Term nat n) :=
  let '(l,r) := c in
  same (start l) a && same (start r) b &&
  match checked_end a (arrows l), checked_end b (arrows r) with
  | Some u,Some v => same u v | _,_ => false end.
Lemma streaming_pair_agrees {n} c (a b : Term nat n) :
  streaming_pair c a b = check_path_pair c a b.
Proof. destruct c; unfold streaming_pair, check_path_pair; now rewrite !checked_end_agrees. Qed.
