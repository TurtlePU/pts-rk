From Stdlib Require Import PeanoNat Lia.
From PTSrk Require Import Ranks.
From PTSrk.Cumulative Require Export TwoSlots.
Local Existing Instance RankSorts.

(** A polynomial can be built inside the original calculus at any
    numeral rank. In the scale clause, replace s by its m-fold iterate. *)
Fixpoint emit {n} (p : poly) (m A s z : Term nat n) :=
  match p with
  | constant c => times c s z
  | plusP a b => emit a m A s (emit b m A s z)
  | scale a => emit a m A (m $ A $ s) z
  end.

Definition decide {n} p c (m A s z : Term nat n) :=
  m $ A $ lam A (shift (emit p m A s z)) $ times c s z.
Definition num4 : Term nat 4 := var (fsucc (fsucc (fsucc fzero))).
Definition realize j p c : Term nat 0 :=
  lam (numeral_type j) (lam (𝓤 j) (lam (endo (var fzero))
    (lam (var (fsucc fzero)) (decide p c num4 X4 s4 z4)))).
Definition inside j := ε & numeral_type j & 𝓤 j & endo (var fzero) & var (fsucc fzero).

Lemma numeral_action j : old (inside j) (num4 $ X4) (endo (endo X4)).
Proof.
  exact (@typ_app nat RankSorts 4 (inside j) _ (church_family (var fzero))
    _ (𝓤 j) (typ_var (fsucc (fsucc (fsucc fzero)))) (typ_var (fsucc (fsucc fzero)))).
Qed.

Lemma emit_typed p j s z : old (inside j) s (endo X4) -> old (inside j) z X4 ->
  old (inside j) (emit p num4 X4 s z) X4.
Proof.
  revert s z. induction p; cbn [emit]; intros s z hs hz.
  - apply (@times_typed RankSorts); assumption.
  - apply IHp1; [assumption | apply IHp2; assumption].
  - apply IHp; [exact (arrow_app _ _ _ _ _ (numeral_action j) hs) | assumption].
Qed.

Theorem realize_typed j p c : old ε (realize j p c) (transform j j).
Proof.
  unfold realize. eapply typ_λ with (ℓ:=S (S j)); [apply numeral_formed |].
  eapply typ_λ with (ℓ:=0); [apply typ_𝓤; reflexivity |].
  eapply typ_λ with (ℓ:=S j); [apply endo_rank; old_var |].
  eapply typ_λ with (ℓ:=j); [old_var |].
  change (old (inside j) (decide p c num4 X4 s4 z4) X4).
  apply arrow_app with (A:=X4).
  - apply arrow_app with (A:=endo X4); [apply numeral_action |].
    eapply typ_λ with (ℓ:=j); [unfold X4; old_var |].
    apply weakening. apply emit_typed; unfold s4, z4; old_var.
  - apply (@times_typed RankSorts); unfold s4, z4; old_var.
Qed.

Lemma emit_replace {n l} (r : Fin n -> Term nat l) p m A s z :
  replace r (emit p m A s z) = emit p (replace r m) (replace r A) (replace r s) (replace r z).
Proof.
  revert s z. induction p; cbn [emit]; intros.
  - apply replace_times.
  - rewrite IHp1, IHp2. reflexivity.
  - apply IHp.
Qed.

Lemma decide_replace {n l} (r : Fin n -> Term nat l) p c m A s z :
  replace r (decide p c m A s z) =
  decide p c (replace r m) (replace r A) (replace r s) (replace r z).
Proof.
  unfold decide, shift. cbn [replace].
  rewrite replace_times, replace_rename, <- emit_replace, rename_replace. reflexivity.
Qed.

Lemma sum_count (s z : obj) a b :
  times a s (times b s z) = times (a + b) s z.
Proof. induction a; simpl; congruence. Qed.

Lemma scale_count j m a (s z : obj) :
  times a (literal j m $ X $ s) z =ᵝ times (m * a) s z.
Proof.
  induction a as [|a ih]; [rewrite Nat.mul_0_r; reflexivity |].
  cbn [times]. rewrite Nat.mul_succ_r, Nat.add_comm, <- sum_count.
  transitivity (literal j m $ X $ s $ times (m * a) s z).
  - cong_simple. exact ih.
  - apply def_equiv_prop. eexists. split; [apply literal_iterates | constructor].
Qed.

Lemma emit_runs j m p (s z : obj) :
  emit p (literal j m) X s z =ᵝ times (eval p m) s z.
Proof.
  revert s z. induction p as [c | a ha b hb | a ha]; cbn [emit eval]; intros.
  - reflexivity.
  - eapply chain; [apply ha |]. rewrite <- sum_count.
    clear ha. generalize (eval a m). intro k. induction k; [apply hb | cbn; cong_simple; exact IHk].
  - eapply chain; [apply ha | apply scale_count].
Qed.

Theorem realize_runs j p c :
  computes j j (realize j p c) (fun m => if Nat.eqb m 0 then c else eval p m).
Proof.
  intro m. unfold realize. eapply chain; [apply eq_in, step_beta |].
  cbn [subst replace]. rewrite decide_replace.
  cbn [num4 replace transpose fin_match eq_rect]. rewrite !shift_literal.
  unfold literal at 2. do 3 apply λ_cong_r.
  change (decide p c (literal j m) X next seed =ᵝ
          count (if Nat.eqb m 0 then c else eval p m)).
  unfold decide. eapply chain.
  - apply def_equiv_prop. eexists. split; [apply literal_iterates | constructor].
  - destruct m; [reflexivity |]. cbn [times Nat.eqb].
    eapply chain; [apply eq_in, step_beta |]. rewrite shift_plug. apply emit_runs.
Qed.

Definition positive_polynomial (h : nat -> nat) :=
  exists p, forall m, 0 < m -> h m = eval p m.

Theorem exact_rank j h :
  (represents (extended ε) j j h <-> positive_polynomial h) /\
  (represents (old ε) j j h <-> positive_polynomial h).
Proof.
  assert (build : positive_polynomial h -> represents (old ε) j j h).
  { intros [p hp]. exists (realize j p (h 0)). split; [apply realize_typed |].
    intros m. pose proof (realize_runs j p (h 0) m) as a.
    destruct m; [exact a | rewrite (hp (S m)) by lia; exact a]. }
  split; split; intros.
  - apply (same_rank j); assumption.
  - apply included, build; assumption.
  - apply (same_rank j), included; assumption.
  - apply build; assumption.
Qed.

Print Assumptions realize_typed.
Print Assumptions realize_runs.
Print Assumptions exact_rank.
