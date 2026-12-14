(** Deep bounded computation-trace templates. The state at field zero is the
    current state; field n is the initial state of an n-step computation.
    The formulas match the existential-edge presentation of ea_traces.
    This module proves syntax and constructive standard-N semantics, not a
    compiler from shallow MM0 proofs into deep Hilbert certificates. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List NArith.NArith Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs BitAccess ArithmeticSemantics ComputationTraces.
Set Implicit Arguments.
Open Scope N_scope.

(** The body is already expressed under the new binder. *)
Definition bounded_forall (bound : term) (body : formula) : formula :=
  All (Imp (le (Var 0) (ren_term S bound)) body).

Theorem bounded_forall_bounded t p : bounded p -> bounded (bounded_forall t p).
Proof. intro Hp. apply B_All; [apply bounded_exists_bound_fresh | exact Hp]. Qed.
Theorem bounded_forall_language t p :
  term_wf TEA t = true -> formula_wf TEA p = true ->
  formula_wf TEA (bounded_forall t p) = true.
Proof. intros Ht Hp. unfold bounded_forall, le; cbn. now rewrite term_wf_ren, Ht, Hp. Qed.
Theorem bounded_forall_scoped n t p :
  scoped_term n t = true -> scoped (S n) p = true ->
  scoped n (bounded_forall t p) = true.
Proof. intros Ht Hp. unfold bounded_forall, le; cbn. now rewrite arithmetic_scoped_lift, Ht, Hp. Qed.
Theorem bounded_forall_ren rho t p :
  ren rho (bounded_forall t p) =
  bounded_forall (ren_term rho t) (ren (up_ren rho) p).
Proof. unfold bounded_forall, le; cbn. now rewrite arithmetic_ren_lift. Qed.
Theorem bounded_forall_subst sigma t p :
  subst sigma (bounded_forall t p) =
  bounded_forall (subst_term sigma t) (subst (up_subst sigma) p).
Proof. unfold bounded_forall, le; cbn. now rewrite arithmetic_subst_lift. Qed.
Theorem bounded_forall_denote rho t p :
  formula_denote rho (bounded_forall t p) <->
  forall x, x <= term_denote rho t -> formula_denote (extend_valuation x rho) p.
Proof. unfold bounded_forall; cbn [formula_denote term_denote le]. now setoid_rewrite term_denote_lift. Qed.

Lemma occurs_zero_ren_up f t :
  occurs_term 0 (ren_term (up_ren f) t) = occurs_term 0 t.
Proof. induction t; cbn; try congruence. destruct n; reflexivity. Qed.
Lemma occurs_zero_subst_up sigma t :
  occurs_term 0 (subst_term (up_subst sigma) t) = occurs_term 0 t.
Proof.
  induction t; cbn; try congruence. destruct n; cbn; [reflexivity |].
  apply occurs_term_ren_S.
Qed.
Theorem bounded_ren f p : bounded p -> bounded (ren f p).
Proof.
  intro Hp. revert f. induction Hp; intro f; cbn; try constructor; auto.
  - now rewrite occurs_zero_ren_up.
Qed.
Theorem bounded_subst sigma p : bounded p -> bounded (subst sigma p).
Proof.
  intro Hp. revert sigma. induction Hp; intro sigma; cbn; try constructor; auto.
  - now rewrite occurs_zero_subst_up.
Qed.

Lemma trace_decidable_imp P Q : decidable P -> decidable Q -> decidable (P -> Q).
Proof. intros [HP|HP] [HQ|HQ]; [left | right | left | left]; tauto. Qed.
Lemma bounded_N_forall_dec_nat (P : N -> Prop) :
  (forall x, decidable (P x)) -> forall n : nat,
  decidable (forall x, x <= N.of_nat n -> P x).
Proof.
  intros HD n. induction n as [|n IH].
  - destruct (HD 0) as [H|H].
    + left. intros x Hx. assert (x = 0) by (cbn in Hx; lia). now subst.
    + right. intro HP. apply H, HP. reflexivity.
  - rewrite Nat2N.inj_succ. destruct IH as [H|H].
    + destruct (HD (N.succ (N.of_nat n))) as [HS|HS].
      * left. intros x Hx. destruct (arithmetic_le_dec x (N.of_nat n)) as [HL|HL].
        -- now apply H.
        -- assert (x = N.succ (N.of_nat n)) by lia. now subst.
      * right. intro HP. apply HS, HP. reflexivity.
    + right. intro HP. apply H. intros x Hx. apply HP. lia.
Qed.
Theorem bounded_N_forall_dec (P : N -> Prop) b :
  (forall x, decidable (P x)) -> decidable (forall x, x <= b -> P x).
Proof.
  intro HD. pose proof (@bounded_N_forall_dec_nat P HD (N.to_nat b)) as H.
  now rewrite N2Nat.id in H.
Qed.
Lemma term_denote_fresh_zero rho t x y :
  occurs_term 0 t = false ->
  term_denote (extend_valuation x rho) t = term_denote (extend_valuation y rho) t.
Proof.
  induction t; cbn; intro H.
  - destruct n; [discriminate | reflexivity].
  - reflexivity.
  - now rewrite IHt.
  - apply orb_false_iff in H as [Ha Hb]. now rewrite IHt1, IHt2.
Qed.
Lemma boundedb_formula_denote_dec p :
  boundedb p = true -> forall rho, decidable (formula_denote rho p).
Proof.
  revert p. fix IH 1. intros p H rho.
  destruct p as [a b|r a|r a b|r a b c|p q|p|p]; cbn in H.
  - apply N.eq_dec.
  - right. tauto.
  - cbn [formula_denote]. destruct (Nat.eqb r 0);
      [apply arithmetic_le_dec | right; tauto].
  - right. tauto.
  - apply andb_true_iff in H as [Hp Hq].
    apply trace_decidable_imp; [now apply IH | now apply IH].
  - apply decidable_not. now apply IH.
  - destruct p as [a b|r a|r a b|r a b c|p q|p|p]; try discriminate.
    destruct p as [a b|r a|r a b|r a b c|p q'|p|p]; try discriminate.
    destruct r; try discriminate.
    destruct a as [x|f|f a|f a b']; try discriminate.
    destruct x; try discriminate.
    apply andb_true_iff in H as [Ht Hq]. apply negb_true_iff in Ht.
    cbn [formula_denote term_denote].
    assert (HE : forall x, term_denote (extend_valuation x rho) b =
      term_denote (extend_valuation 0 rho) b).
    { intro x. now apply term_denote_fresh_zero. }
    apply decidable_iff with (Q := forall x,
      x <= term_denote (extend_valuation 0 rho) b ->
      formula_denote (extend_valuation x rho) q).
    + split; intros HP x Hx; apply HP; now rewrite HE in *.
    + apply bounded_N_forall_dec. intro x. now apply IH.
Qed.
Theorem bounded_formula_denote_dec p :
  bounded p -> forall rho, decidable (formula_denote rho p).
Proof. intro Hp. apply boundedb_formula_denote_dec. now apply boundedb_complete. Qed.

(** R has new state at variable zero and old state at variable one.
    External parameters start at variable two. Both state witnesses are
    bounded by B, independently of the numerical trace payload. *)
Definition trace_step_formula (c w B i : term) (R : formula) : formula :=
  bounded_exists B
    (bounded_exists (ren_term S B)
      (And
        (field_formula (ren_term S (ren_term S c))
          (ren_term S (ren_term S w)) (succ (ren_term S (ren_term S i))) (Var 1))
        (And
          (field_formula (ren_term S (ren_term S c))
            (ren_term S (ren_term S w)) (ren_term S (ren_term S i)) (Var 0)) R))).
Definition trace_edges_formula (c w n B : term) (R : formula) : formula :=
  bounded_forall n
    (Imp (le (succ (Var 0)) (ren_term S n))
      (trace_step_formula (ren_term S c) (ren_term S w) (ren_term S B) (Var 0)
        (ren (up_ren (up_ren S)) R))).
Definition trace_head_formula (c w B : term) : formula :=
  bounded_exists B (field_formula (ren_term S c) (ren_term S w) zero (Var 0)).
Definition sequence_bound_formula (c w n : term) : formula :=
  Not (le (exp2 (mul w n)) c).
Definition trace_formula (c w n a B : term) (R : formula) : formula :=
  And (sequence_bound_formula c w (succ n))
    (And (field_formula c w n a)
      (And (trace_head_formula c w B) (trace_edges_formula c w n B R))).
Definition half_graph_formula (c q : term) : formula :=
  Or (Eq c (add q q)) (Eq c (succ (add q q))).
Definition halving_relation_formula : formula := half_graph_formula (Var 1) (Var 0).

Theorem half_graph_formula_bounded c q : bounded (half_graph_formula c q).
Proof. apply B_Imp; [apply B_Not, B_Eq | apply B_Eq]. Qed.
Theorem half_graph_formula_language c q :
  term_wf TEA c = true -> term_wf TEA q = true ->
  formula_wf TEA (half_graph_formula c q) = true.
Proof. intros Hc Hq. unfold half_graph_formula, Or, add, succ; cbn. now rewrite Hc, Hq. Qed.
Theorem half_graph_formula_scoped m c q :
  scoped_term m c = true -> scoped_term m q = true ->
  scoped m (half_graph_formula c q) = true.
Proof. intros Hc Hq. unfold half_graph_formula, Or, add, succ; cbn. now rewrite Hc, Hq. Qed.
Theorem half_graph_formula_ren rho c q :
  ren rho (half_graph_formula c q) = half_graph_formula (ren_term rho c) (ren_term rho q).
Proof. reflexivity. Qed.
Theorem half_graph_formula_subst sigma c q :
  subst sigma (half_graph_formula c q) =
  half_graph_formula (subst_term sigma c) (subst_term sigma q).
Proof. reflexivity. Qed.

Definition bounded_half_trace_formula (c w n a B : term) : formula :=
  trace_formula c w n a B halving_relation_formula.

Theorem trace_step_formula_bounded c w B i R :
  bounded R -> bounded (trace_step_formula c w B i R).
Proof.
  intro HR. unfold trace_step_formula.
  apply bounded_exists_bounded, bounded_exists_bounded, arithmetic_bounded_and.
  - apply field_formula_bounded.
  - apply arithmetic_bounded_and; [apply field_formula_bounded | exact HR].
Qed.
Theorem trace_edges_formula_bounded c w n B R :
  bounded R -> bounded (trace_edges_formula c w n B R).
Proof.
  intro HR. apply bounded_forall_bounded, B_Imp; [apply B_Rel2 |].
  apply trace_step_formula_bounded, bounded_ren, HR.
Qed.
Theorem trace_head_formula_bounded c w B : bounded (trace_head_formula c w B).
Proof. apply bounded_exists_bounded, field_formula_bounded. Qed.
Theorem sequence_bound_formula_bounded c w n : bounded (sequence_bound_formula c w n).
Proof. apply B_Not, B_Rel2. Qed.
Theorem trace_formula_bounded c w n a B R :
  bounded R -> bounded (trace_formula c w n a B R).
Proof.
  intro HR. apply arithmetic_bounded_and; [apply sequence_bound_formula_bounded |].
  apply arithmetic_bounded_and; [apply field_formula_bounded |].
  apply arithmetic_bounded_and; [apply trace_head_formula_bounded |].
  now apply trace_edges_formula_bounded.
Qed.
Theorem bounded_half_trace_formula_bounded c w n a B : bounded (bounded_half_trace_formula c w n a B).
Proof. apply trace_formula_bounded, half_graph_formula_bounded. Qed.

Theorem trace_step_formula_language c w B i R :
  term_wf TEA c = true -> term_wf TEA w = true ->
  term_wf TEA B = true -> term_wf TEA i = true -> formula_wf TEA R = true ->
  formula_wf TEA (trace_step_formula c w B i R) = true.
Proof.
  intros Hc Hw HB Hi HR. apply bounded_exists_language; [exact HB |].
  apply bounded_exists_language; [now rewrite term_wf_ren |].
  unfold And; cbn [formula_wf].
  assert (HF1 : formula_wf TEA
    (field_formula (ren_term S (ren_term S c)) (ren_term S (ren_term S w))
      (succ (ren_term S (ren_term S i))) (Var 1)) = true).
  { apply field_formula_language; cbn; repeat rewrite term_wf_ren; auto. }
  assert (HF0 : formula_wf TEA
    (field_formula (ren_term S (ren_term S c)) (ren_term S (ren_term S w))
      (ren_term S (ren_term S i)) (Var 0)) = true).
  { apply field_formula_language; cbn; repeat rewrite term_wf_ren; auto. }
  now rewrite HF1, HF0, HR.
Qed.
Theorem trace_edges_formula_language c w n B R :
  term_wf TEA c = true -> term_wf TEA w = true ->
  term_wf TEA n = true -> term_wf TEA B = true -> formula_wf TEA R = true ->
  formula_wf TEA (trace_edges_formula c w n B R) = true.
Proof.
  intros Hc Hw Hn HB HR. apply bounded_forall_language; [exact Hn |].
  cbn [formula_wf]. apply andb_true_iff; split.
  - unfold le, succ; cbn. now rewrite term_wf_ren.
  - apply trace_step_formula_language; cbn; rewrite ?term_wf_ren, ?formula_wf_ren; auto.
Qed.
Theorem trace_head_formula_language c w B :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA B = true ->
  formula_wf TEA (trace_head_formula c w B) = true.
Proof.
  intros Hc Hw HB. apply bounded_exists_language; [exact HB |].
  apply field_formula_language; cbn; rewrite ?term_wf_ren; auto.
Qed.
Theorem sequence_bound_formula_language c w n :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  formula_wf TEA (sequence_bound_formula c w n) = true.
Proof. intros Hc Hw Hn. unfold sequence_bound_formula, le, exp2, mul; cbn. now rewrite Hc, Hw, Hn. Qed.
Theorem trace_formula_language c w n a B R :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA a = true -> term_wf TEA B = true -> formula_wf TEA R = true ->
  formula_wf TEA (trace_formula c w n a B R) = true.
Proof.
  intros Hc Hw Hn Ha HB HR. unfold trace_formula, And; cbn [formula_wf].
  rewrite sequence_bound_formula_language, field_formula_language,
    trace_head_formula_language, trace_edges_formula_language; cbn; auto.
Qed.
Theorem bounded_half_trace_formula_language c w n a B :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA a = true -> term_wf TEA B = true ->
  formula_wf TEA (bounded_half_trace_formula c w n a B) = true.
Proof. intros. apply trace_formula_language; auto. Qed.
Theorem trace_formula_delta0 c w n a B R :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA a = true -> term_wf TEA B = true -> delta0b TEA R = true ->
  delta0b TEA (trace_formula c w n a B R) = true.
Proof.
  intros Hc Hw Hn Ha HB HR. apply delta0b_correct in HR as [HRw HRb].
  apply delta0b_correct; split.
  - now apply trace_formula_language.
  - now apply trace_formula_bounded.
Qed.
Theorem bounded_half_trace_formula_delta0 c w n a B :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA a = true -> term_wf TEA B = true ->
  delta0b TEA (bounded_half_trace_formula c w n a B) = true.
Proof. intros. apply trace_formula_delta0; auto. Qed.

Theorem trace_step_formula_scoped m c w B i R :
  scoped_term m c = true -> scoped_term m w = true ->
  scoped_term m B = true -> scoped_term m i = true -> scoped (S (S m)) R = true ->
  scoped m (trace_step_formula c w B i R) = true.
Proof.
  intros Hc Hw HB Hi HR. apply bounded_exists_scoped; [exact HB |].
  apply bounded_exists_scoped; [now rewrite arithmetic_scoped_lift |].
  unfold And; cbn [scoped].
  assert (HF1 : scoped (S (S m))
    (field_formula (ren_term S (ren_term S c)) (ren_term S (ren_term S w))
      (succ (ren_term S (ren_term S i))) (Var 1)) = true).
  { apply field_formula_scoped; cbn; repeat rewrite arithmetic_scoped_lift; auto. }
  assert (HF0 : scoped (S (S m))
    (field_formula (ren_term S (ren_term S c)) (ren_term S (ren_term S w))
      (ren_term S (ren_term S i)) (Var 0)) = true).
  { apply field_formula_scoped; cbn; repeat rewrite arithmetic_scoped_lift; auto. }
  now rewrite HF1, HF0, HR.
Qed.
Lemma trace_relation_lift_scoped m R :
  scoped (S (S m)) R = true -> scoped (S (S (S m))) (ren (up_ren (up_ren S)) R) = true.
Proof.
  intro HR. eapply scoped_ren; [|exact HR].
  intros [|[|x]] Hx; cbn; lia.
Qed.
Theorem trace_edges_formula_scoped m c w n B R :
  scoped_term m c = true -> scoped_term m w = true ->
  scoped_term m n = true -> scoped_term m B = true -> scoped (S (S m)) R = true ->
  scoped m (trace_edges_formula c w n B R) = true.
Proof.
  intros Hc Hw Hn HB HR. apply bounded_forall_scoped; [exact Hn |].
  cbn [scoped]. apply andb_true_iff; split.
  - unfold le, succ; cbn. now rewrite arithmetic_scoped_lift.
  - apply trace_step_formula_scoped; cbn; rewrite ?arithmetic_scoped_lift;
      auto using trace_relation_lift_scoped.
Qed.
Theorem trace_head_formula_scoped m c w B :
  scoped_term m c = true -> scoped_term m w = true -> scoped_term m B = true ->
  scoped m (trace_head_formula c w B) = true.
Proof.
  intros Hc Hw HB. apply bounded_exists_scoped; [exact HB |].
  apply field_formula_scoped; cbn; rewrite ?arithmetic_scoped_lift; auto.
Qed.
Theorem sequence_bound_formula_scoped m c w n :
  scoped_term m c = true -> scoped_term m w = true -> scoped_term m n = true ->
  scoped m (sequence_bound_formula c w n) = true.
Proof. intros Hc Hw Hn. unfold sequence_bound_formula, le, exp2, mul; cbn. now rewrite Hc, Hw, Hn. Qed.
Theorem trace_formula_scoped m c w n a B R :
  scoped_term m c = true -> scoped_term m w = true -> scoped_term m n = true ->
  scoped_term m a = true -> scoped_term m B = true -> scoped (S (S m)) R = true ->
  scoped m (trace_formula c w n a B R) = true.
Proof.
  intros Hc Hw Hn Ha HB HR. unfold trace_formula, And; cbn [scoped].
  rewrite sequence_bound_formula_scoped, field_formula_scoped,
    trace_head_formula_scoped, trace_edges_formula_scoped; cbn; auto.
Qed.
Theorem bounded_half_trace_formula_scoped m c w n a B :
  scoped_term m c = true -> scoped_term m w = true -> scoped_term m n = true ->
  scoped_term m a = true -> scoped_term m B = true ->
  scoped m (bounded_half_trace_formula c w n a B) = true.
Proof. intros. apply trace_formula_scoped; auto. Qed.

Theorem trace_step_formula_ren rho c w B i R :
  ren rho (trace_step_formula c w B i R) =
  trace_step_formula (ren_term rho c) (ren_term rho w) (ren_term rho B)
    (ren_term rho i) (ren (up_ren (up_ren rho)) R).
Proof.
  unfold trace_step_formula. repeat rewrite bounded_exists_ren.
  cbn [ren And]. repeat rewrite field_formula_ren.
  cbn [ren_term succ]. repeat rewrite arithmetic_ren_lift. reflexivity.
Qed.
Theorem trace_step_formula_subst sigma c w B i R :
  subst sigma (trace_step_formula c w B i R) =
  trace_step_formula (subst_term sigma c) (subst_term sigma w) (subst_term sigma B)
    (subst_term sigma i) (subst (up_subst (up_subst sigma)) R).
Proof.
  unfold trace_step_formula. repeat rewrite bounded_exists_subst.
  cbn [subst And]. repeat rewrite field_formula_subst.
  cbn [subst_term succ]. repeat rewrite arithmetic_subst_lift. reflexivity.
Qed.
Lemma trace_relation_ren_lift rho R :
  ren (up_ren (up_ren (up_ren rho))) (ren (up_ren (up_ren S)) R) =
  ren (up_ren (up_ren S)) (ren (up_ren (up_ren rho)) R).
Proof. rewrite !ren_comp. apply ren_ext. intros [|[|x]]; reflexivity. Qed.
Lemma trace_relation_subst_lift sigma R :
  subst (up_subst (up_subst (up_subst sigma))) (ren (up_ren (up_ren S)) R) =
  ren (up_ren (up_ren S)) (subst (up_subst (up_subst sigma)) R).
Proof.
  rewrite subst_ren, ren_subst. apply subst_ext. intros [|[|x]]; cbn; try reflexivity.
  rewrite !ren_term_comp. apply ren_term_ext. reflexivity.
Qed.
Theorem trace_edges_formula_ren rho c w n B R :
  ren rho (trace_edges_formula c w n B R) =
  trace_edges_formula (ren_term rho c) (ren_term rho w) (ren_term rho n)
    (ren_term rho B) (ren (up_ren (up_ren rho)) R).
Proof.
  unfold trace_edges_formula. rewrite bounded_forall_ren. cbn [ren].
  rewrite trace_step_formula_ren. unfold le, succ. cbn [ren ren_term].
  repeat rewrite arithmetic_ren_lift. now rewrite trace_relation_ren_lift.
Qed.
Theorem trace_edges_formula_subst sigma c w n B R :
  subst sigma (trace_edges_formula c w n B R) =
  trace_edges_formula (subst_term sigma c) (subst_term sigma w) (subst_term sigma n)
    (subst_term sigma B) (subst (up_subst (up_subst sigma)) R).
Proof.
  unfold trace_edges_formula. rewrite bounded_forall_subst. cbn [subst].
  rewrite trace_step_formula_subst. unfold le, succ. cbn [subst subst_term].
  repeat rewrite arithmetic_subst_lift. now rewrite trace_relation_subst_lift.
Qed.
Theorem trace_head_formula_ren rho c w B :
  ren rho (trace_head_formula c w B) =
  trace_head_formula (ren_term rho c) (ren_term rho w) (ren_term rho B).
Proof.
  unfold trace_head_formula. rewrite bounded_exists_ren, field_formula_ren.
  cbn [ren_term zero]. now repeat rewrite arithmetic_ren_lift.
Qed.
Theorem trace_head_formula_subst sigma c w B :
  subst sigma (trace_head_formula c w B) =
  trace_head_formula (subst_term sigma c) (subst_term sigma w) (subst_term sigma B).
Proof.
  unfold trace_head_formula. rewrite bounded_exists_subst, field_formula_subst.
  cbn [subst_term zero]. now repeat rewrite arithmetic_subst_lift.
Qed.
Theorem trace_formula_ren rho c w n a B R :
  ren rho (trace_formula c w n a B R) =
  trace_formula (ren_term rho c) (ren_term rho w) (ren_term rho n)
    (ren_term rho a) (ren_term rho B) (ren (up_ren (up_ren rho)) R).
Proof.
  unfold trace_formula. cbn [ren And].
  rewrite field_formula_ren, trace_head_formula_ren, trace_edges_formula_ren. reflexivity.
Qed.
Theorem trace_formula_subst sigma c w n a B R :
  subst sigma (trace_formula c w n a B R) =
  trace_formula (subst_term sigma c) (subst_term sigma w) (subst_term sigma n)
    (subst_term sigma a) (subst_term sigma B) (subst (up_subst (up_subst sigma)) R).
Proof.
  unfold trace_formula. cbn [subst And].
  rewrite field_formula_subst, trace_head_formula_subst, trace_edges_formula_subst. reflexivity.
Qed.
Theorem bounded_half_trace_formula_ren rho c w n a B :
  ren rho (bounded_half_trace_formula c w n a B) =
  bounded_half_trace_formula (ren_term rho c) (ren_term rho w) (ren_term rho n)
    (ren_term rho a) (ren_term rho B).
Proof. apply trace_formula_ren. Qed.
Theorem bounded_half_trace_formula_subst sigma c w n a B :
  subst sigma (bounded_half_trace_formula c w n a B) =
  bounded_half_trace_formula (subst_term sigma c) (subst_term sigma w) (subst_term sigma n)
    (subst_term sigma a) (subst_term sigma B).
Proof. apply trace_formula_subst. Qed.
Theorem trace_formula_no_extra_variables m c w n a B R x :
  (m <= x)%nat -> scoped_term m c = true -> scoped_term m w = true ->
  scoped_term m n = true -> scoped_term m a = true -> scoped_term m B = true ->
  scoped (S (S m)) R = true -> occurs x (trace_formula c w n a B R) = false.
Proof.
  intros Hx Hc Hw Hn Ha HB HR. apply scoped_no_occurs with (n := m); [exact Hx |].
  now apply trace_formula_scoped.
Qed.
Theorem trace_induction_recognized c w n a B R :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA a = true -> term_wf TEA B = true -> delta0b TEA R = true ->
  axiom_formula TEA (EAInd (trace_formula c w n a B R)) =
  Some (induction_formula (trace_formula c w n a B R)).
Proof. intros. apply delta0_induction_recognized. now apply trace_formula_delta0. Qed.

Definition trace_relation_denote (rho : valuation) (R : formula) (old new : N) : Prop :=
  formula_denote (extend_valuation new (extend_valuation old rho)) R.

Lemma bounded_conjunction_denote rho p q : bounded p -> bounded q ->
  (formula_denote rho (And p q) <-> formula_denote rho p /\ formula_denote rho q).
Proof. intros Hp Hq. apply conjunction_denote; now apply bounded_formula_denote_dec. Qed.
Lemma bounded_existential_denote rho t p : bounded p ->
  (formula_denote rho (bounded_exists t p) <->
    exists x, x <= term_denote rho t /\ formula_denote (extend_valuation x rho) p).
Proof. intro Hp. apply bounded_exists_denote. intro x. now apply bounded_formula_denote_dec. Qed.

Theorem trace_step_formula_denote rho c w B i R : bounded R ->
  (formula_denote rho (trace_step_formula c w B i R) <->
    exists x, x <= term_denote rho B /\
      exists y, y <= term_denote rho B /\
        (x = field_at (N.to_nat (term_denote rho w)) (term_denote rho c)
               (S (N.to_nat (term_denote rho i))) /\
          (y = field_at (N.to_nat (term_denote rho w)) (term_denote rho c)
                 (N.to_nat (term_denote rho i)) /\ trace_relation_denote rho R x y))).
Proof.
  intro HR. unfold trace_step_formula.
  rewrite bounded_existential_denote.
  - setoid_rewrite bounded_existential_denote.
    + setoid_rewrite bounded_conjunction_denote.
      * setoid_rewrite bounded_conjunction_denote.
        -- setoid_rewrite field_formula_access.
           cbn [term_denote succ arithmetic_fn1].
           repeat setoid_rewrite term_denote_lift.
           setoid_rewrite N2Nat.inj_succ. reflexivity.
        -- apply field_formula_bounded.
        -- exact HR.
      * apply field_formula_bounded.
      * apply arithmetic_bounded_and; [apply field_formula_bounded | exact HR].
    + apply arithmetic_bounded_and; [apply field_formula_bounded |].
      apply arithmetic_bounded_and; [apply field_formula_bounded | exact HR].
  - apply bounded_exists_bounded, arithmetic_bounded_and; [apply field_formula_bounded |].
    apply arithmetic_bounded_and; [apply field_formula_bounded | exact HR].
Qed.

Theorem trace_step_formula_access rho c w B i R : bounded R ->
  (formula_denote rho (trace_step_formula c w B i R) <->
    field_at (N.to_nat (term_denote rho w)) (term_denote rho c)
      (S (N.to_nat (term_denote rho i))) <= term_denote rho B /\
    field_at (N.to_nat (term_denote rho w)) (term_denote rho c)
      (N.to_nat (term_denote rho i)) <= term_denote rho B /\
    trace_relation_denote rho R
      (field_at (N.to_nat (term_denote rho w)) (term_denote rho c)
        (S (N.to_nat (term_denote rho i))))
      (field_at (N.to_nat (term_denote rho w)) (term_denote rho c)
        (N.to_nat (term_denote rho i)))).
Proof.
  intro HR. rewrite trace_step_formula_denote by exact HR.
  split.
  - intros [x [Hx [y [Hy [Ex [Ey Hxy]]]]]]. subst x y. auto.
  - intros [Hx [Hy HRxy]]. do 2 eexists; [exact Hx |].
    do 2 eexists; [exact Hy |]. repeat split; auto.
Qed.

Lemma trace_relation_lift_denote rho R i x y :
  trace_relation_denote (extend_valuation i rho) (ren (up_ren (up_ren S)) R) x y <->
  trace_relation_denote rho R x y.
Proof.
  unfold trace_relation_denote. rewrite formula_denote_ren.
  apply formula_denote_ext. intros [|[|k]]; reflexivity.
Qed.

Lemma trace_N_le_nat a b : a <= b <-> (N.to_nat a <= N.to_nat b)%nat.
Proof. rewrite <- N.compare_le_iff, N2Nat.inj_compare, Nat.compare_le_iff. reflexivity. Qed.

Theorem trace_edges_formula_denote rho c w n B R : bounded R ->
  (formula_denote rho (trace_edges_formula c w n B R) <->
    forall i : nat, (i < N.to_nat (term_denote rho n))%nat ->
      field_at (N.to_nat (term_denote rho w)) (term_denote rho c) (S i) <= term_denote rho B /\
      field_at (N.to_nat (term_denote rho w)) (term_denote rho c) i <= term_denote rho B /\
      trace_relation_denote rho R
        (field_at (N.to_nat (term_denote rho w)) (term_denote rho c) (S i))
        (field_at (N.to_nat (term_denote rho w)) (term_denote rho c) i)).
Proof.
  intro HR. unfold trace_edges_formula. rewrite bounded_forall_denote.
  cbn [formula_denote le term_denote succ arithmetic_fn1].
  setoid_rewrite term_denote_lift.
  setoid_rewrite trace_step_formula_access; [|now apply bounded_ren].
  repeat setoid_rewrite term_denote_lift.
  setoid_rewrite trace_relation_lift_denote.
  cbn [term_denote extend_valuation]. split.
  - intros H i Hi. specialize (H (N.of_nat i)). rewrite Nat2N.id in H.
    apply H; apply trace_N_le_nat; rewrite ?N2Nat.inj_succ, ?Nat2N.id; lia.
  - intros H i Hi HSi. apply H. apply trace_N_le_nat in HSi.
    rewrite N2Nat.inj_succ in HSi. lia.
Qed.

Theorem trace_head_formula_denote rho c w B :
  formula_denote rho (trace_head_formula c w B) <->
  field_at (N.to_nat (term_denote rho w)) (term_denote rho c) 0 <= term_denote rho B.
Proof.
  unfold trace_head_formula. rewrite bounded_existential_denote by apply field_formula_bounded.
  setoid_rewrite field_formula_access. repeat setoid_rewrite term_denote_lift.
  cbn [term_denote zero]. split.
  - intros [x [Hx Ex]]. cbn in Ex. now rewrite <- Ex.
  - intro H. eexists. split; [exact H | reflexivity].
Qed.
Theorem sequence_bound_formula_denote rho c w n :
  formula_denote rho (sequence_bound_formula c w n) <->
  term_denote rho c < pow2 (N.to_nat (term_denote rho w) * N.to_nat (term_denote rho n)).
Proof.
  unfold sequence_bound_formula, pow2; cbn [formula_denote term_denote le exp2 mul arithmetic_fn1 arithmetic_fn2].
  rewrite Nat2N.inj_mul, !N2Nat.id. cbn [Nat.eqb]. lia.
Qed.

(** The head bound and adjacent edge witnesses cover all n+1 states,
    including the zero-step case. *)
Theorem trace_formula_denote rho c w n a B R : bounded R ->
  (formula_denote rho (trace_formula c w n a B R) <->
    bounded_trace (trace_relation_denote rho R) (term_denote rho B)
      (N.to_nat (term_denote rho w)) (N.to_nat (term_denote rho n))
      (term_denote rho a) (term_denote rho c)).
Proof.
  intro HR. unfold trace_formula.
  repeat rewrite bounded_conjunction_denote by
    (repeat first [assumption | apply arithmetic_bounded_and |
       apply sequence_bound_formula_bounded | apply field_formula_bounded |
       apply trace_head_formula_bounded | apply trace_edges_formula_bounded]).
  rewrite sequence_bound_formula_denote, field_formula_access,
    trace_head_formula_denote, trace_edges_formula_denote by exact HR.
  cbn [term_denote succ arithmetic_fn1]. rewrite N2Nat.inj_succ.
  unfold bounded_trace. split.
  - intros [Hcap [Ha [Hhead Hedges]]]. split; [exact Hcap |].
    split; [symmetry; exact Ha |]. split.
    + intros [|i] Hi; [exact Hhead |].
      destruct (Hedges i ltac:(lia)) as [Hbound _]. exact Hbound.
    + intros i Hi. exact (proj2 (proj2 (Hedges i Hi))).
  - intros [Hcap [Ha [Hstates Hedges]]]. split; [exact Hcap |].
    split; [symmetry; exact Ha |]. split.
    + apply Hstates. lia.
    + intros i Hi. split; [apply Hstates; lia |].
      split; [apply Hstates; lia | now apply Hedges].
Qed.

Theorem half_graph_formula_denote rho c q :
  formula_denote rho (half_graph_formula c q) <->
  n_half_graph (term_denote rho c) (term_denote rho q).
Proof.
  unfold half_graph_formula, n_half_graph, Or.
  cbn [formula_denote term_denote add succ arithmetic_fn1 arithmetic_fn2].
  destruct (N.eq_dec (term_denote rho c) (term_denote rho q + term_denote rho q)); tauto.
Qed.
Theorem halving_relation_formula_denote rho x y :
  trace_relation_denote rho halving_relation_formula x y <-> y = N.div2 x.
Proof.
  unfold trace_relation_denote, halving_relation_formula.
  rewrite half_graph_formula_denote, n_half_graph_iff. reflexivity.
Qed.
Theorem bounded_half_trace_formula_denote rho c w n a B :
  formula_denote rho (bounded_half_trace_formula c w n a B) <->
  bounded_trace (fun x y => y = N.div2 x) (term_denote rho B)
    (N.to_nat (term_denote rho w)) (N.to_nat (term_denote rho n))
    (term_denote rho a) (term_denote rho c).
Proof.
  unfold bounded_half_trace_formula. rewrite trace_formula_denote by apply half_graph_formula_bounded.
  unfold bounded_trace. setoid_rewrite halving_relation_formula_denote. reflexivity.
Qed.

Theorem bounded_half_trace_formula_computation rho c w n a B width steps initial bound :
  initial <= bound -> bound < field_base width ->
  term_denote rho c = halving_trace width steps initial ->
  term_denote rho w = N.of_nat width -> term_denote rho n = N.of_nat steps ->
  term_denote rho a = initial -> term_denote rho B = bound ->
  formula_denote rho (bounded_half_trace_formula c w n a B).
Proof.
  intros Ha HB Hc Hw Hn Hinit Hbound. rewrite bounded_half_trace_formula_denote,
    Hc, Hw, Hn, Hinit, Hbound, !Nat2N.id.
  unfold halving_trace. apply packed_trace_correct; [exact Ha | exact HB | |].
  - intros x Hx. pose proof (halving_decreases x). lia.
  - intros x Hx. reflexivity.
Qed.

Theorem bounded_half_trace_formula_unique rho c d w n a B :
  formula_denote rho (bounded_half_trace_formula c w n a B) ->
  formula_denote rho (bounded_half_trace_formula d w n a B) ->
  term_denote rho c = term_denote rho d.
Proof.
  rewrite !bounded_half_trace_formula_denote. apply bounded_trace_function_unique.
Qed.

(** Exact specialization used by MM0 half_trace: the initial value itself
    bounds every state, since halving never increases a natural number. *)
Definition half_trace_formula (c w n a : term) : formula :=
  bounded_half_trace_formula c w n a a.
Theorem half_trace_formula_bounded c w n a : bounded (half_trace_formula c w n a).
Proof. apply bounded_half_trace_formula_bounded. Qed.
Theorem half_trace_formula_delta0 c w n a :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA a = true -> delta0b TEA (half_trace_formula c w n a) = true.
Proof. intros. apply bounded_half_trace_formula_delta0; auto. Qed.
Theorem half_trace_formula_scoped m c w n a :
  scoped_term m c = true -> scoped_term m w = true -> scoped_term m n = true ->
  scoped_term m a = true -> scoped m (half_trace_formula c w n a) = true.
Proof. intros. apply bounded_half_trace_formula_scoped; auto. Qed.
Theorem half_trace_formula_ren rho c w n a :
  ren rho (half_trace_formula c w n a) =
  half_trace_formula (ren_term rho c) (ren_term rho w) (ren_term rho n) (ren_term rho a).
Proof. apply bounded_half_trace_formula_ren. Qed.
Theorem half_trace_formula_subst sigma c w n a :
  subst sigma (half_trace_formula c w n a) =
  half_trace_formula (subst_term sigma c) (subst_term sigma w)
    (subst_term sigma n) (subst_term sigma a).
Proof. apply bounded_half_trace_formula_subst. Qed.
Theorem half_trace_formula_denote rho c w n a :
  formula_denote rho (half_trace_formula c w n a) <->
  bounded_trace n_half_graph (term_denote rho a)
    (N.to_nat (term_denote rho w)) (N.to_nat (term_denote rho n))
    (term_denote rho a) (term_denote rho c).
Proof.
  unfold half_trace_formula. rewrite bounded_half_trace_formula_denote.
  unfold bounded_trace. setoid_rewrite n_half_graph_iff. reflexivity.
Qed.
Theorem half_trace_formula_computation rho c w n a width steps initial :
  initial < field_base width ->
  term_denote rho c = halving_trace width steps initial ->
  term_denote rho w = N.of_nat width -> term_denote rho n = N.of_nat steps ->
  term_denote rho a = initial -> formula_denote rho (half_trace_formula c w n a).
Proof.
  intros Hw Hc Hwidth Hn Ha. rewrite half_trace_formula_denote,
    Hc, Hwidth, Hn, Ha, !Nat2N.id. now apply halving_trace_correct.
Qed.
Theorem half_trace_formula_unique rho c d w n a :
  formula_denote rho (half_trace_formula c w n a) ->
  formula_denote rho (half_trace_formula d w n a) -> term_denote rho c = term_denote rho d.
Proof. rewrite !half_trace_formula_denote. apply halving_trace_unique. Qed.

Print Assumptions bounded_ren.
Print Assumptions bounded_subst.
Print Assumptions bounded_formula_denote_dec.
Print Assumptions trace_formula_delta0.
Print Assumptions trace_formula_scoped.
Print Assumptions trace_formula_subst.
Print Assumptions trace_formula_no_extra_variables.
Print Assumptions trace_induction_recognized.
Print Assumptions trace_step_formula_denote.
Print Assumptions trace_edges_formula_denote.
Print Assumptions trace_formula_denote.
Print Assumptions bounded_half_trace_formula_denote.
Print Assumptions bounded_half_trace_formula_computation.
Print Assumptions bounded_half_trace_formula_unique.
Print Assumptions half_trace_formula_delta0.
Print Assumptions half_trace_formula_denote.
Print Assumptions half_trace_formula_computation.
Print Assumptions half_trace_formula_unique.
