From Stdlib Require Import PeanoNat Lia.
From PTSrk Require Import Ranks.
From PTSrk.Cumulative Require Export RankLimits.

(** q = true computes the quotient, q = false the remainder. The state
    selects a slot. Only the quotient advances it on crossing a pair. *)
Definition slots {n} (A : Term nat n) := arrow A (endo A).
Definition first {n} (A : Term nat n) :=
  lam A (lam (shift A) (var (fsucc fzero))).
Definition bump {n} (q : bool) (s x : Term nat n) := if q then s $ x else x.
Definition turn {n} (q : bool) (A s : Term nat n) :=
  lam (slots A) (lam (shift A) (lam (shift (shift A))
    (var (fsucc (fsucc fzero)) $ var fzero $
      bump q (shift (shift (shift s))) (var (fsucc fzero))))).
Definition X4 : Term nat 4 := var (fsucc (fsucc fzero)).
Definition s4 : Term nat 4 := var (fsucc fzero).
Definition z4 : Term nat 4 := var fzero.
Definition program j (q : bool) : Term nat 0 :=
  lam (numeral_type (S j)) (lam (𝓤 j) (lam (endo (var fzero))
    (lam (var (fsucc fzero))
      (var (fsucc (fsucc (fsucc fzero))) $
        slots X4 $ turn q X4 s4 $ first X4 $
        z4 $ bump (negb q) s4 z4)))).

Local Existing Instance RankSorts.

Lemma arrow_app {n} (G : Ctx nat n) f u A B :
  old G f (arrow A B) -> old G u A -> old G (f $ u) B.
Proof.
  intros hf hu. pose proof (@typ_app nat RankSorts _ G _ (shift B) _ A hf hu) as h.
  rewrite shift_plug in h. exact h.
Qed.

Lemma endo_rank {n} (G : Ctx nat n) j A :
  old G A (𝓤 j) -> old G (endo A) (𝓤 (S j)).
Proof.
  intro h. eapply typ_Π with (ℓₜ:=j) (ℓᵤ:=j).
  - exact h.
  - exact (@weakening nat _ _ RankSorts _ _ A h).
  - change (S j = Nat.max (S j) j). lia.
Qed.

Lemma slots_rank {n} (G : Ctx nat n) j A :
  old G A (𝓤 j) -> old G (slots A) (𝓤 (S j)).
Proof.
  intro h. eapply typ_Π with (ℓₜ:=j) (ℓᵤ:=S j).
  - exact h.
  - exact (@weakening nat _ _ RankSorts _ _ A (endo_rank G j A h)).
  - change (S j = Nat.max (S j) (S j)). lia.
Qed.

Ltac old_var := try unfold old; cbn [shift rename]; match goal with
  |- @typ nat RankSorts _ ?G (var ?x) _ => exact (@typ_var nat RankSorts _ G x) end.

Definition body_ctx j := ε & numeral_type (S j) & 𝓤 j &
  endo (var fzero) & var (fsucc fzero).

Lemma typed_turn j q :
  old (body_ctx j) (turn q X4 s4) (endo (slots X4)).
Proof.
  unfold turn. eapply typ_λ with (ℓ:=S j); [apply slots_rank; unfold X4; old_var |].
  eapply typ_λ with (ℓ:=j); [unfold X4; old_var |].
  eapply typ_λ with (ℓ:=j); [unfold X4; old_var |].
  pose (A := shift (shift (shift X4))).
  apply arrow_app with (A:=A).
  - apply arrow_app with (A:=A). old_var. old_var.
  - destruct q; cbn [bump]; [apply arrow_app with (A:=A); unfold s4 |]; old_var.
Qed.

Theorem typed_program j q :
  old ε (program j q) (transform (S j) j).
Proof.
  unfold program. eapply typ_λ with (ℓ:=S (S (S j))); [apply numeral_formed |].
  eapply typ_λ with (ℓ:=0); [apply typ_𝓤; reflexivity |].
  eapply typ_λ with (ℓ:=S j); [apply endo_rank; old_var |].
  eapply typ_λ with (ℓ:=j); [old_var |].
  pose (A := X4). pose (C := slots A).
  pose proof (@typ_app nat RankSorts 4 (body_ctx j) _ (church_family (var fzero))
    C (𝓤 (S j)) (typ_var (fsucc (fsucc (fsucc fzero))))
    (slots_rank _ _ _ (@typ_var nat RankSorts _ (body_ctx j)
      (fsucc (fsucc fzero))))) as hc.
  apply arrow_app with (A:=A).
  - apply arrow_app with (A:=A); [|unfold z4; old_var].
    apply arrow_app with (A:=C).
    + exact (arrow_app _ _ _ (endo C) (endo C) hc (typed_turn j q)).
    + unfold C, slots, first, A, X4. eapply typ_λ with (ℓ:=j); [old_var |].
      eapply typ_λ with (ℓ:=j); old_var.
  - destruct q; cbn [negb bump]; unfold s4, z4; [|apply arrow_app with (A:=A)]; old_var.
Qed.

Definition state q n := times n (turn q X next) (first X).
Lemma rotate q n a b :
  state q (S n) $ a $ b =ᵝ state q n $ b $ bump q next a.
Proof.
  unfold state. cbn [times]. destruct q;
    eapply chain; [apply app_congr, app_congr, eq_in, step_beta | |
                   apply app_congr, app_congr, eq_in, step_beta |].
  all: cbn [subst replace transpose fin_match eq_rect bump];
    eapply chain; [apply app_congr, eq_in, step_beta |];
    cbn [subst replace transpose fin_match eq_rect];
    eapply chain; [apply eq_in, step_beta |];
    cbn [subst replace transpose fin_match eq_rect];
    unfold shift; rewrite !replace_rename; cbn [transpose fin_match eq_rect];
    rewrite !replace_replace; cbn [replace next shift rename fin_match eq_rect];
    rewrite ?replace_rename, ?replace_var; reflexivity.
Qed.

Lemma begin_slots q a b : state q 0 $ a $ b =ᵝ a.
Proof.
  eapply chain; [apply app_congr, eq_in, step_beta |].
  eapply chain; [apply eq_in, step_beta |]. change (shift a ◁ b =ᵝ a).
  rewrite shift_plug. reflexivity.
Qed.

Lemma by_twos (P : nat -> Prop) : P 0 -> P 1 ->
  (forall n, P n -> P (S (S n))) -> forall n, P n.
Proof.
  intros a b step n. enough (P n /\ P (S n)) by tauto.
  induction n; split; intuition.
Qed.

Lemma remainder n :
  state false n $ seed $ (next $ seed) =ᵝ count (parity n).
Proof.
  induction n using by_twos.
  - apply begin_slots.
  - eapply chain; [apply rotate | apply begin_slots].
  - eapply chain; [apply rotate |]. eapply chain; [apply rotate |].
    replace (parity (S (S n))) with (parity n) by
      (unfold parity; replace (S (S n)) with (n + 1 * 2) by lia; rewrite Nat.Div0.mod_add; reflexivity).
    exact IHn.
Qed.

Lemma quotient n : forall d,
  state true n $ count d $ count d =ᵝ count (half n + d).
Proof.
  induction n using by_twos; intro d.
  - apply begin_slots.
  - eapply chain; [apply rotate | apply begin_slots].
  - eapply chain; [apply rotate |]. eapply chain; [apply rotate |].
    replace (half (S (S n)) + d) with (half n + S d) by
      (unfold half; replace (S (S n)) with (n + 1 * 2) by lia; rewrite Nat.div_add by lia; lia).
    exact (IHn (S d)).
Qed.

Lemma shift_literal {n} j m : shift (@literal n j m) = literal j m.
Proof.
  unfold literal, shift. cbn [rename].
  enough (forall k, rename (weak (weak (weak (@fsucc n))))
    (times k (var (fsucc fzero)) (var fzero) : Term nat (S (S (S n)))) =
    times k (var (fsucc fzero)) (var fzero)) as e by (rewrite e; reflexivity).
  induction k; [reflexivity | cbn [times rename]; rewrite IHk; reflexivity].
Qed.

Definition answer (q : bool) := if q then half else parity.

Theorem run_program j q : computes (S j) j (program j q) (answer q).
Proof.
  intro n. unfold program. eapply chain; [apply eq_in, step_beta |].
  cbn [subst replace transpose fin_match eq_rect].
  rewrite !shift_literal. unfold literal at 2. do 3 apply λ_cong_r.
  transitivity (literal (S j) n $ slots X $ turn q X next $ first X $
          seed $ bump (negb q) next seed); [destruct q; reflexivity |].
  transitivity (state q n $ seed $ bump (negb q) next seed).
  - apply app_congr, app_congr. apply def_equiv_prop. exists (state q n).
    split; [apply literal_iterates | constructor].
  - destruct q; [pose proof (quotient n 0) as h; rewrite Nat.add_0_r in h; exact h | apply remainder].
Qed.

Theorem one_drop j :
  represents (old ε) (S j) j parity /\ represents (old ε) (S j) j half /\
  represents (extended ε) (S j) j parity /\ represents (extended ε) (S j) j half.
Proof.
  assert (w : forall q, represents (old ε) (S j) j (answer q)).
  { intro q. exists (program j q). split; [apply typed_program | apply run_program]. }
  split; [exact (w false) |]. split; [exact (w true) |].
  split; apply included; [exact (w false) | exact (w true)].
Qed.

Print Assumptions typed_program.
Print Assumptions run_program.
Print Assumptions one_drop.
