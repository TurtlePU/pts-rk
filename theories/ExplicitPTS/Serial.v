From Stdlib Require Import Arith.PeanoNat List Lia.
Import ListNotations.

Definition bits c n := n * (c * Nat.log2_up (n+2)).

Lemma length_gap c n m : 2 <= c -> n < m -> bits c n + 2 <= bits c m.
Proof.
  intros C L; unfold bits.
  assert (M : Nat.log2_up (n+2) <= Nat.log2_up (m+2))
    by (apply Nat.log2_up_le_mono; lia).
  assert (P : 0 < Nat.log2_up (n+2)) by (apply Nat.log2_up_pos; lia).
  transitivity (S n * (c * Nat.log2_up (n+2))).
  - simpl Nat.mul at 2; nia.
  - apply Nat.mul_le_mono; [lia | apply Nat.mul_le_mono_l; exact M].
Qed.

Lemma appended_bit_invalid c n : 2 <= c -> ~ exists m, bits c m = S (bits c n).
Proof.
  intros C [m E]; destruct (Nat.lt_trichotomy m n) as [L|[->|L]].
  - pose proof (length_gap _ _ _ C L); lia.
  - lia.
  - pose proof (length_gap _ _ _ C L); lia.
Qed.

(** The state and its transition may perform arbitrary private work in a
    round. Only the head of the untouched suffix is available to read. *)
Inductive action (state : Type) :=
| halt (verdict : bool) | work (next : state) | read (next : option bool -> state).
Arguments halt {_} _.
Arguments work {_} _.
Arguments read {_} _.

Fixpoint run {state} (step : state -> action state) rounds s (input : list bool) :=
  match rounds with 0 => None
  | S k => match step s with
    | halt answer => Some answer
    | work next => run step k next input
    | read next => match input with
      | [] => run step k (next None) []
      | b::tl => run step k (next (Some b)) tl end
    end end.

Lemma untouched_suffix {state} (step : state -> action state) r :
  forall s prefix suffix, r <= length prefix ->
    run step r s (prefix ++ suffix) = run step r s prefix.
Proof.
  induction r; intros s prefix suffix L; simpl; auto.
  destruct (step s); auto; [apply IHr; lia |].
  destruct prefix; simpl in *; [lia | apply IHr; lia].
Qed.

Theorem serial_lower_bound {state} (step : state -> action state) s c :
  2 <= c ->
  (forall input r, run step r s input = Some true -> exists n, length input = bits c n) ->
  forall input r, run step r s input = Some true -> length input < r.
Proof.
  intros C framing input r accepted.
  destruct (Nat.lt_ge_cases (length input) r) as [L|R]; auto.
  destruct (framing _ _ accepted) as [n N].
  assert (A : run step r s (input ++ [false]) = Some true)
    by (rewrite untouched_suffix by assumption; exact accepted).
  destruct (framing _ _ A) as [m M]; rewrite length_app, N in M; simpl in M.
  exfalso; apply (appended_bit_invalid c n C); exists m; lia.
Qed.

(** If a malformed word may contain an arbitrarily long physical bit list,
    there is no cleanup-work bound in its word count alone. One active-pair
    contraction can remove at most two old input agents. The premise below
    tracks those original agents, irrespective of how much new data is made. *)
Inductive disposal : nat -> nat -> nat -> Prop :=
| no_work remaining : disposal 0 remaining remaining
| interaction work before after final :
    after <= before -> before <= after+2 -> disposal work after final ->
    disposal (S work) before final.

Lemma disposal_bound work before after :
  disposal work before after -> before <= 2*work + after.
Proof. induction 1; lia. Qed.

Theorem malformed_word_work (bound : nat -> nat) n :
  exists len, forall work, disposal work len 0 -> bound (S n) < work.
Proof.
  exists (2 * bound (S n) + 1); intros w H; apply disposal_bound in H; lia.
Qed.
