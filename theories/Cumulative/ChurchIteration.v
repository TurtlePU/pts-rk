From Stdlib Require Import PeanoNat Lia.
From PTSrk Require Import Ranks.
From PTSrk.Cumulative Require Import Rules.

(** N j = Π X:U_j. (X → X) → X → X on the original annotated syntax. *)
Definition arrow {n} (A B : Term nat n) := Π A (shift B).
Definition endo {n} (A : Term nat n) := arrow A A.
Definition church_family {n} (X : Term nat n) := endo (endo X).
Definition numeral_type {n} j : Term nat n :=
  Π (𝓤 j) (church_family (var fzero)).

Lemma numeral_formed {n} (G : Ctx nat n) j :
  old G (numeral_type j) (𝓤 (S (S j))).
Proof.
  unfold numeral_type, church_family, endo, arrow, shift. cbn.
  eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=S (S j)).
  - apply typ_𝓤. reflexivity.
  - eapply typ_Π with (ℓₜ:=S j) (ℓᵤ:=S j).
    1,2: eapply typ_Π with (ℓₜ:=j) (ℓᵤ:=j);
      try match goal with |- @typ _ _ _ ?D (var ?i) _ => exact (@typ_var nat RankSorts _ D i) end;
      change (S j = Nat.max (S j) j); lia.
    change (S (S j) = Nat.max (S (S j)) (S j)). lia.
  - change (S (S j) = Nat.max 1 (S (S j))). lia.
Qed.

(** One application rule for each of the carrier, endomap, and seed. *)
Lemma iterate_at (sig : Sort_sig nat) {n} (G : Ctx nat n) j (k e a : Term nat n) :
  @typ nat sig _ G (numeral_type j) (𝓤 (S (S j))) ->
  @typ nat sig _ G k (numeral_type (S (S j))) ->
  @typ nat sig _ G e (endo (numeral_type j)) ->
  @typ nat sig _ G a (numeral_type j) ->
  @typ nat sig _ G (k $ numeral_type j $ e $ a) (numeral_type j).
Proof.
  intros hN hk he ha.
  pose proof (@typ_app nat sig _ G k (church_family (var fzero))
               (numeral_type j) (𝓤 (S (S j))) hk hN) as carrier.
  change (@typ nat sig _ G (k $ numeral_type j)
              (endo (endo (numeral_type j)))) in carrier.
  pose proof (@typ_app nat sig _ G _ _ e _ carrier he) as applied.
  change (@typ nat sig _ G (k $ numeral_type j $ e) (endo (numeral_type j))) in applied.
  exact (@typ_app nat sig _ G _ _ a _ applied ha).
Qed.

Theorem old_iteration {n} (G : Ctx nat n) j k e a :
  old G k (numeral_type (S (S j))) -> old G e (endo (numeral_type j)) ->
  old G a (numeral_type j) -> old G (k $ numeral_type j $ e $ a) (numeral_type j).
Proof. apply iterate_at, numeral_formed. Qed.

Theorem cumulative_iteration {n} (G : Ctx nat n) j k e a :
  extended G k (numeral_type (S (S j))) -> extended G e (endo (numeral_type j)) ->
  extended G a (numeral_type j) -> extended G (k $ numeral_type j $ e $ a) (numeral_type j).
Proof. apply iterate_at, embed, numeral_formed. Qed.

Fixpoint times {n} (k : nat) (e a : Term nat n) : Term nat n :=
  match k with 0 => a | S l => e $ times l e a end.
Definition literal {n} j k : Term nat n :=
  lam (𝓤 j) (lam (endo (var fzero))
    (lam (var (fsucc fzero)) (times k (var (fsucc fzero)) (var fzero)))).

Lemma times_typed (sig : Sort_sig nat) {n} (G : Ctx nat n) k A e a :
  @typ nat sig _ G e (endo A) -> @typ nat sig _ G a A ->
  @typ nat sig _ G (times k e a) A.
Proof.
  intros he ha. induction k as [|k ih]; [exact ha |].
  pose proof (@typ_app nat sig _ G e (shift A) _ A he ih) as h.
  unfold subst, shift in h. rewrite replace_rename, replace_var in h. exact h.
Qed.

Lemma literal_typed {n} (G : Ctx nat n) j k :
  old G (literal j k) (numeral_type j).
Proof.
  unfold literal, numeral_type, church_family, endo, arrow.
  eapply typ_λ with (ℓ:=0); [apply typ_𝓤; reflexivity |].
  eapply typ_λ with (ℓ:=S j).
  - eapply typ_Π with (ℓₜ:=j) (ℓᵤ:=j).
    + exact (@typ_var nat RankSorts _ _ fzero).
    + exact (@typ_var nat RankSorts _ _ (fsucc fzero)).
    + change (S j = Nat.max (S j) j). lia.
  - eapply typ_λ with (ℓ:=j).
    + exact (@typ_var nat RankSorts _ _ (fsucc fzero)).
    + apply times_typed.
      * exact (@typ_var nat RankSorts _ _ (fsucc fzero)).
      * exact (@typ_var nat RankSorts _ _ fzero).
Qed.

Lemma replace_times {m n} (f : Fin m -> Term nat n) k e a :
  replace f (times k e a) = times k (replace f e) (replace f a).
Proof. induction k; simpl; congruence. Qed.

Theorem literal_iterates {n} j k (X e a : Term nat n) :
  literal j k $ X $ e $ a ↠ᵝ times k e a.
Proof.
  unfold literal. eapply rtc_step; [apply step_app_left, step_app_left, step_beta |].
  cbn [subst replace]. rewrite replace_times.
  eapply rtc_step; [apply step_app_left, step_beta |].
  cbn [subst replace]. rewrite replace_times.
  eapply rtc_step; [apply step_beta |].
  unfold subst. rewrite replace_times.
  change (times k (shift e ◁ a) a ↠ᵝ times k e a).
  unfold subst, shift. rewrite replace_rename, replace_var. apply rtc_refl.
Qed.

Print Assumptions literal_typed.
Print Assumptions old_iteration.
Print Assumptions cumulative_iteration.
Print Assumptions literal_iterates.
