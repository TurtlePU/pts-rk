From Stdlib Require Import List Lia.
From PTSrk.PTS Require Import Syntax Reduction DefEq.
From PTSrk.Lib Require Import AbstractRewriting.

Fixpoint tokens {n} (t : Term nat n) : nat :=
  match t with
  | Π a b | lam a b => S (tokens a + tokens b)
  | app f a => S (tokens f + tokens a)
  | _ => 1
  end.

(** Offsets count constructor tokens from zero, including the domains of
    lambdas. They are relative to the source of each individual arrow. *)
Inductive marked {n} : nat -> Term nat n -> Term nat n -> Prop :=
| beta A b v : marked 0 (app (lam A b) v) (b ◁ v)
| pi_left p a a' b : marked p a a' -> marked (S p) (Π a b) (Π a' b)
| pi_right p a b b' : @marked (S n) p b b' ->
    marked (S (tokens a + p)) (Π a b) (Π a b')
| lam_left p a a' b : marked p a a' -> marked (S p) (lam a b) (lam a' b)
| lam_right p a b b' : @marked (S n) p b b' ->
    marked (S (tokens a + p)) (lam a b) (lam a b')
| app_left p f f' a : marked p f f' -> marked (S p) (app f a) (app f' a)
| app_right p f a a' : marked p a a' ->
    marked (S (tokens f + p)) (app f a) (app f a').

Lemma marked_offset {n p} {s t : Term nat n} : marked p s t -> p < tokens s.
Proof. induction 1; simpl; lia. Qed.

Lemma marked_step {n} (s t : Term nat n) :
  s →ᵝ t <-> exists p, marked p s t.
Proof.
  split.
  - induction 1; repeat match goal with H : ex _ |- _ => destruct H end;
      eexists; econstructor; eassumption.
  - intros [p H]; induction H; constructor; assumption.
Qed.

Record path n := Path { start : Term nat n; arrows : list (nat * Term nat n) }.
Arguments Path {_} _ _.
Arguments start {_} _.
Arguments arrows {_} _.

Fixpoint follows {n} (a : Term nat n) (xs : list (nat * Term nat n))
    (z : Term nat n) : Prop :=
  match xs with
  | nil => a = z
  | (p,b) :: rest => marked p a b /\ follows b rest z
  end.

Lemma follows_reduction {n} (a z : Term nat n) :
  a ↠ᵝ z <-> exists xs, follows a xs z.
Proof.
  split.
  - induction 1 as [a|a b z H _ [xs E]].
    + exists nil; reflexivity.
    + apply marked_step in H as [p H]; exists ((p,b)::xs); split; assumption.
  - intros [xs H]; revert a H; induction xs as [|[p b] xs IH]; simpl.
    + intros a ->; constructor.
    + intros a [M R]; eapply rtc_step; [apply marked_step; eauto | now apply IH].
Qed.

Definition certificate n := (path n * path n)%type.
Definition valid {n} (c : certificate n) (a b : Term nat n) :=
  let '(l,r) := c in start l = a /\ start r = b /\
  exists z, follows a (arrows l) z /\ follows b (arrows r) z.

Theorem certificate_conversion {n} (a b : Term nat n) :
  a =ᵝ b <-> exists c, valid c a b.
Proof.
  rewrite def_equiv_prop; split.
  - intros [z [H K]]. apply follows_reduction in H as [xs H].
    apply follows_reduction in K as [ys K].
    exists (Path a xs, Path b ys); simpl; eauto 8.
  - intros [[l r] [_ [_ [z [H K]]]]]; exists z; split;
      apply follows_reduction; eauto.
Qed.
