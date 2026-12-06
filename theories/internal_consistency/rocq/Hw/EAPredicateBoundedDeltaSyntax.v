(** A guarded bounded matrix for every accepted original-EA Delta0 formula.
    Canonical bounded universals are retained inside the matrix. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAPredicateNormalization EAPredicateBoundedTerms EAPredicateBoundedSyntax
  EAPredicateBoundedGrowth EAPredicateBoundedUniformTerms EAPredicateBoundedSemantics.
Unset Implicit Arguments.

Fixpoint epb_delta_height p :=
  match p with
  | Eq a b | Rel2 _ a b => Nat.max (epb_term_height a) (epb_term_height b)
  | Imp p q => Nat.max (epb_delta_height p) (epb_delta_height q)
  | Not p => epb_delta_height p
  | All (Imp (Rel2 0 (Var 0) t) q) => epb_term_height t + epb_delta_height q
  | _ => 0
  end.
Fixpoint epb_seed n :=
  match n with 0 => zero | S k => add (Var k) (epb_seed k) end.
Definition epb_delta_raw_bound n p := epb_iter (epb_delta_height p) (epb_seed n).
Definition epb_delta_bound n p := epb_term_bound (epb_delta_raw_bound n p).

Fixpoint epb_delta_formula p f cap :=
  match p with
  | Eq a b => epb_binary_atom false a b f cap
  | Rel2 0 a b => epb_binary_atom true a b f cap
  | Imp p q => Imp (epb_delta_formula p f cap) (epb_delta_formula q f cap)
  | Not p => Not (epb_delta_formula p f cap)
  | All (Imp (Rel2 0 (Var 0) t) q) =>
      bounded_forall (Var cap)
        (Imp (epb_binary_atom true (Var 0) t (epn_under f) (S cap))
          (epb_delta_formula q (epn_under f) (S cap)))
  | _ => epb_false cap
  end.
Definition epb_delta_matrix n p f cap :=
  And (epb_term_graph (epb_delta_bound n p) f cap cap) (epb_delta_formula p f cap).
Definition epb_delta_existential n p := Ex (epb_delta_matrix n p S 0).
Definition epb_normalize_delta0 n p :=
  if delta0b TEA p && scoped n p then Some (epb_delta_existential n p) else None.
Definition epb_delta_negative n p := epn_negative_sentence (S n) (epb_delta_matrix n p S 0).

Lemma epb_seed_language n : term_wf TEA (epb_seed n) = true.
Proof. induction n; cbn; auto. Qed.
Lemma epb_seed_scoped n : scoped_term n (epb_seed n) = true.
Proof.
  induction n; [reflexivity|]. cbn [epb_seed add scoped_term].
  rewrite (scoped_term_mono n (S n) (epb_seed n) ltac:(lia) IHn).
  rewrite andb_true_r. apply Nat.ltb_lt. lia.
Qed.
Lemma epb_iter_language k t : term_wf TEA t = true -> term_wf TEA (epb_iter k t) = true.
Proof. intro H. induction k; cbn [epb_iter epb_grow exp2 succ term_wf]; auto. Qed.
Lemma epb_iter_scoped k n t : scoped_term n t = true -> scoped_term n (epb_iter k t) = true.
Proof. intro H. induction k; cbn [epb_iter epb_grow exp2 succ scoped_term]; auto. Qed.
Lemma epb_delta_bound_language n p : term_wf TEA (epb_delta_bound n p) = true.
Proof. apply epb_term_bound_language, epb_iter_language, epb_seed_language. Qed.
Lemma epb_delta_bound_scoped n p : scoped_term n (epb_delta_bound n p) = true.
Proof. apply epb_term_bound_scoped, epb_iter_scoped, epb_seed_scoped. Qed.

Lemma epb_delta_formula_language p : bounded p -> forall f cap,
  formula_wf TPred (epb_delta_formula p f cap) = true.
Proof.
  intro H. induction H; intros f cap; cbn [epb_delta_formula]; try reflexivity.
  - apply epb_binary_atom_language.
  - destruct r; [apply epb_binary_atom_language|reflexivity].
  - exact (IHbounded f cap).
  - cbn [formula_wf]. now rewrite IHbounded1, IHbounded2.
  - cbn [bounded_forall formula_wf le ren_term term_wf].
    now rewrite epb_binary_atom_language, IHbounded.
Qed.
Lemma epb_delta_formula_bounded p : bounded p -> forall f cap, bounded (epb_delta_formula p f cap).
Proof.
  intro H. induction H; intros f cap; cbn [epb_delta_formula]; try (apply B_Not, B_Eq).
  - apply epb_binary_atom_bounded.
  - destruct r; [apply epb_binary_atom_bounded|apply B_Not, B_Eq].
  - apply B_Not, IHbounded.
  - apply B_Imp; [apply IHbounded1|apply IHbounded2].
  - apply bounded_forall_bounded, B_Imp; [apply epb_binary_atom_bounded|apply IHbounded].
Qed.
Lemma epb_under_slots n m f : (forall i, i < n -> f i < m) ->
  forall i, i < S n -> epn_under f i < S m.
Proof. intros H [|i] Hi; cbn [epn_under]; [lia|specialize (H i ltac:(lia)); lia]. Qed.

Theorem epb_delta_formula_scoped p : bounded p -> forall n m f cap,
  scoped n p = true -> (forall i, i < n -> f i < m) -> cap < m ->
  scoped m (epb_delta_formula p f cap) = true.
Proof.
  intro H. induction H; intros n m f cap Hs Hf HC; cbn [epb_delta_formula].
  - cbn [scoped] in Hs. apply andb_true_iff in Hs as [Ha Hb].
    exact (epb_binary_atom_scoped false a b n m f cap Ha Hb Hf HC).
  - unfold epb_false. cbn [scoped scoped_term]. apply andb_true_iff; split; now apply Nat.ltb_lt.
  - destruct r.
    + cbn [scoped] in Hs. apply andb_true_iff in Hs as [Ha Hb].
      exact (epb_binary_atom_scoped true a b n m f cap Ha Hb Hf HC).
    + unfold epb_false. cbn [scoped scoped_term]. apply andb_true_iff; split; now apply Nat.ltb_lt.
  - unfold epb_false. cbn [scoped scoped_term]. apply andb_true_iff; split; now apply Nat.ltb_lt.
  - cbn [scoped]. exact (IHbounded n m f cap Hs Hf HC).
  - cbn [scoped] in Hs. apply andb_true_iff in Hs as [Hp Hq]. cbn [scoped].
    now rewrite (IHbounded1 n m f cap Hp Hf HC), (IHbounded2 n m f cap Hq Hf HC).
  - cbn [scoped scoped_term] in Hs. apply andb_true_iff in Hs as [Ht Hp].
    apply bounded_forall_scoped; [cbn; now apply Nat.ltb_lt|]. cbn [scoped].
    rewrite (epb_binary_atom_scoped true (Var 0) t (S n) (S m) (epn_under f) (S cap)
      eq_refl Ht (epb_under_slots n m f Hf) ltac:(lia)),
      (IHbounded (S n) (S m) (epn_under f) (S cap) Hp (epb_under_slots n m f Hf) ltac:(lia)).
    reflexivity.
Qed.

Theorem epb_delta_matrix_delta0 n p f cap : bounded p ->
  delta0b TPred (epb_delta_matrix n p f cap) = true.
Proof.
  intro Hp. apply delta0b_correct. split.
  - unfold epb_delta_matrix. cbn [And formula_wf].
    now rewrite epb_term_graph_language, (epb_delta_formula_language p Hp).
  - apply arithmetic_bounded_and; [apply epb_term_graph_bounded|now apply epb_delta_formula_bounded].
Qed.
Theorem epb_delta_matrix_scoped n p m f cap : bounded p -> scoped n p = true ->
  (forall i, i < n -> f i < m) -> cap < m -> scoped m (epb_delta_matrix n p f cap) = true.
Proof.
  intros Hp Hs Hf HC. unfold epb_delta_matrix. cbn [And scoped].
  rewrite (epb_term_graph_scoped _ n m f cap cap (epb_delta_bound_scoped n p) Hf HC HC),
    (epb_delta_formula_scoped p Hp n m f cap Hs Hf HC). reflexivity.
Qed.
Theorem epb_delta_negative_guard n p : bounded p -> scoped n p = true ->
  pi1_pred_sentenceb (epb_delta_negative n p) = true.
Proof.
  intros Hp Hs. pose proof (epb_delta_matrix_delta0 n p S 0 Hp) as HG.
  unfold delta0b in HG. apply andb_true_iff in HG as [WG BG].
  unfold pi1_pred_sentenceb, epb_delta_negative. apply andb_true_iff. split.
  - apply andb_true_iff. split.
    + apply epn_all_language. exact WG.
    + unfold closed, epn_negative_sentence. rewrite epb_all_scoped, Nat.add_0_r.
      apply (epb_delta_matrix_scoped n p (S n) S 0 Hp Hs); intros; lia.
  - now apply epn_negative_matrix.
Qed.
Theorem epb_normalize_delta0_guard n p q : epb_normalize_delta0 n p = Some q ->
  delta0b TEA p = true /\ scoped n p = true /\ q = epb_delta_existential n p.
Proof.
  unfold epb_normalize_delta0. destruct (delta0b TEA p && scoped n p) eqn:H; [|discriminate].
  intro E. inversion E; subst q. apply andb_true_iff in H. tauto.
Qed.

Print Assumptions epb_delta_matrix_delta0.
Print Assumptions epb_delta_matrix_scoped.
Print Assumptions epb_delta_negative_guard.
Print Assumptions epb_normalize_delta0_guard.
