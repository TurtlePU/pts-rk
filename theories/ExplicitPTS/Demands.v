From Stdlib Require Import List Lia.
From PTSrk.PTS Require Import Syntax.
From PTSrk.ExplicitPTS Require Import Paths Judgment.

Inductive demand n := some_sort | literal (T : Term nat n).
Arguments some_sort {_}.
Arguments literal {_} _.

Definition length_of {n} (d : demand n) :=
  match d with some_sort => 0 | literal T => tokens T end.

(** Visit each explicit occurrence once with the demand imposed by its
    parent. The cast target's erasure has a separate endpoint comparison. *)
Fixpoint demands {n} (e : explicit n) (wanted : demand n) : nat :=
  length_of wanted +
  match e with
  | variable _ | universe _ => 0
  | product d b => demands d some_sort + demands b some_sort
  | abstraction d B b => demands d some_sort + demands b (literal B)
  | application A B f a => demands f (literal (Π A B)) + demands a (literal A)
  | cast t d (l,r) => demands t (literal (start l)) + demands d some_sort + tokens (start r)
  end.

Fixpoint tail_words {n} (xs : list (nat * Term nat n)) :=
  match xs with nil => 1 | (_,t) :: rest => 2 + tokens t + tail_words rest end.
Definition path_words {n} (p : path n) := tokens (start p) + tail_words (arrows p).
Fixpoint words {n} (e : explicit n) : nat :=
  S (match e with
  | variable _ | universe _ => 0
  | product d b => words d + words b
  | abstraction d B b => words d + tokens B + words b
  | application A B f a => tokens A + tokens B + words f + words a
  | cast t d (l,r) => words t + words d + path_words l + path_words r
  end).

Lemma occurrence_budget {n} (e : explicit n) : forall d,
  demands e d <= length_of d + 2 * words e.
Proof.
  induction e; intros d; cbn [demands words]; try lia.
  - specialize (IHe1 some_sort); specialize (IHe2 some_sort); cbn in *; lia.
  - specialize (IHe1 some_sort); specialize (IHe2 (literal t)); cbn in *; lia.
  - specialize (IHe1 (literal (Π t t0))); specialize (IHe2 (literal t)); cbn in *; lia.
  - destruct c as [l r]; specialize (IHe1 (literal (start l))); specialize (IHe2 some_sort).
    unfold path_words; cbn in *; lia.
Qed.

Fixpoint context_demands {n} (D : context n) : nat :=
  match D with empty => 0 | extend G d => context_demands G + demands d some_sort end.
Fixpoint context_words {n} (D : context n) : nat :=
  match D with empty => 1 | extend G d => S (context_words G + words d) end.

Theorem expected_types {n} (D : context n) (e : explicit n) T :
  context_demands D + demands e (literal T) <=
  2 * (context_words D + words e + tokens T).
Proof.
  assert (C : context_demands D <= 2 * context_words D).
  { clear e T; induction D as [|n D IH d]; cbn [context_demands context_words]; [lia |].
    pose proof (occurrence_budget d some_sort); cbn [length_of] in *; lia. }
  pose proof (occurrence_budget e (literal T)); cbn [length_of] in *; lia.
Qed.
