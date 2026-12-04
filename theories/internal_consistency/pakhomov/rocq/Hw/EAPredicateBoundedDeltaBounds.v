(** One uniform cap covers every bounded quantifier instance and every
    term computation, including the cap's own evaluation. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder EANativeCodingAlgebra SumRelationalSemantics
  EAPredicateBoundedTermSemantics EAPredicateBoundedGrowth EAPredicateBoundedUniformTerms
  EAPredicateBoundedDeltaSyntax.
Unset Implicit Arguments.

Fixpoint epb_delta_ready M rho p c : Prop :=
  match p with
  | Eq a b | Rel2 _ a b =>
      (forall v, er_term_denote M rho a v -> epb_term_eval M rho a c v) /\
      (forall v, er_term_denote M rho b v -> epb_term_eval M rho b c v)
  | Imp p q => epb_delta_ready M rho p c /\ epb_delta_ready M rho q c
  | Not p => epb_delta_ready M rho p c
  | All (Imp (Rel2 0 (Var 0) t) q) =>
      (forall x v, er_term_denote M (er_extend M x rho) t v ->
        epb_term_eval M (er_extend M x rho) t c v) /\
      (forall x v, er_term_denote M (er_extend M x rho) t v -> er_order M x v ->
        epb_delta_ready M (er_extend M x rho) q c)
  | _ => True
  end.

Section Bounds.
Context (M : ea_rel_structure) (classic : sum_classical) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem epb_delta_ready_monotone p : bounded p -> forall rho c d,
  er_order M c d -> epb_delta_ready M rho p c -> epb_delta_ready M rho p d.
Proof.
  intro H. induction H; intros rho c0 d Hcd HR; cbn [epb_delta_ready] in *; try exact I.
  - destruct HR as [Ha Hb]. split; intros v Hv;
      (eapply (epb_term_eval_monotone M classic HM); [exact Hcd|auto]).
  - destruct HR as [Ha Hb]. split; intros v Hv;
      (eapply (epb_term_eval_monotone M classic HM); [exact Hcd|auto]).
  - now apply (IHbounded rho c0 d).
  - destruct HR as [Hp Hq]. split; [now apply (IHbounded1 rho c0 d)|now apply (IHbounded2 rho c0 d)].
  - destruct HR as [Ht Hp]. split.
    + intros x v Hv. exact (epb_term_eval_monotone M classic HM t (er_extend M x rho)
        c0 d v Hcd (Ht x v Hv)).
    + intros x v Hv Hx. exact (IHbounded (er_extend M x rho) c0 d Hcd (Hp x v Hv Hx)).
Qed.

Theorem epb_delta_uniform p : bounded p -> forall steps k rho tau seed b c,
  scoped k p = true -> epb_delta_height p <= steps ->
  (forall i, i < k -> er_order M (rho i) b) ->
  er_term_denote M tau seed b -> er_term_denote M tau (epb_iter steps seed) c ->
  epb_delta_ready M rho p c.
Proof.
  intro H. induction H; intros steps k rho tau seed b0 c0 Hs Hheight Hvals Hb HC;
    cbn [epb_delta_ready epb_delta_height] in *; try exact I.
  - cbn [scoped] in Hs. apply andb_true_iff in Hs as [Ha Hb0]. split; intros v Hv.
    + apply (epb_uniform_term M classic HM steps a rho tau seed b0 c0 v); try assumption.
      * pose proof (Nat.le_max_l (epb_term_height a) (epb_term_height b)). lia.
      * intros i Hi. apply Hvals. exact (epb_scoped_occurrence a k i Ha Hi).
    + apply (epb_uniform_term M classic HM steps b rho tau seed b0 c0 v); try assumption.
      * pose proof (Nat.le_max_r (epb_term_height a) (epb_term_height b)). lia.
      * intros i Hi. apply Hvals. exact (epb_scoped_occurrence b k i Hb0 Hi).
  - cbn [scoped] in Hs. apply andb_true_iff in Hs as [Ha Hb0]. split; intros v Hv.
    + apply (epb_uniform_term M classic HM steps a rho tau seed b0 c0 v); try assumption.
      * pose proof (Nat.le_max_l (epb_term_height a) (epb_term_height b)). lia.
      * intros i Hi. apply Hvals. exact (epb_scoped_occurrence a k i Ha Hi).
    + apply (epb_uniform_term M classic HM steps b rho tau seed b0 c0 v); try assumption.
      * pose proof (Nat.le_max_r (epb_term_height a) (epb_term_height b)). lia.
      * intros i Hi. apply Hvals. exact (epb_scoped_occurrence b k i Hb0 Hi).
  - exact (IHbounded steps k rho tau seed b0 c0 Hs Hheight Hvals Hb HC).
  - cbn [scoped] in Hs. apply andb_true_iff in Hs as [Hp Hq]. split.
    + apply (IHbounded1 steps k rho tau seed b0 c0 Hp); try assumption.
      pose proof (Nat.le_max_l (epb_delta_height p) (epb_delta_height q)). lia.
    + apply (IHbounded2 steps k rho tau seed b0 c0 Hq); try assumption.
      pose proof (Nat.le_max_r (epb_delta_height p) (epb_delta_height q)). lia.
  - cbn [scoped scoped_term] in Hs. apply andb_true_iff in Hs as [Ht Hp].
    assert (Htv : forall x i, occurs_term i t = true -> er_order M (er_extend M x rho i) b0).
    { intros x [|i] Hi; [rewrite H in Hi; discriminate|]. cbn [er_extend].
      apply Hvals. pose proof (epb_scoped_occurrence t (S k) (S i) Ht Hi). lia. }
    split.
    + intros x v Hv. apply (epb_uniform_term M classic HM steps t (er_extend M x rho)
        tau seed b0 c0 v); auto; lia.
    + intros x v Hv Hx.
      destruct (er_term_total M A tau (epb_iter (epb_term_height t) seed)) as [d HD].
      pose proof (epb_uniform_term M classic HM (epb_term_height t) t (er_extend M x rho)
        tau seed b0 d v (Nat.le_refl _) (Htv x) Hb HD Hv) as HV.
      apply (IHbounded (steps - epb_term_height t) (S k) (er_extend M x rho)
        tau (epb_iter (epb_term_height t) seed) d c0 Hp).
      * lia.
      * intros [|i] Hi; cbn [er_extend].
        -- exact (ean_order_transitive M classic HM x v d Hx
            (epb_term_eval_bound M _ t d v HV)).
        -- exact (ean_order_transitive M classic HM (rho i) b0 d (Hvals i ltac:(lia))
            (epb_iter_lower M classic HM _ tau seed b0 d Hb HD)).
      * exact HD.
      * rewrite <- epb_iter_add. replace (steps - epb_term_height t + epb_term_height t)
          with steps by lia. exact HC.
Qed.

Theorem epb_seed_covers n rho b : er_term_denote M rho (epb_seed n) b ->
  forall i, i < n -> er_order M (rho i) b.
Proof.
  revert b. induction n; intros b HB i Hi; [lia|].
  destruct HB as [x [d [Hx [HD Hadd]]]]. destruct (Nat.eq_dec i n) as [->|Hne].
  - apply (proj2 (er_order_proper M A (rho n) x b b Hx (er_eq_refl M A b))).
    exact (ean_add_lower_left M classic HM x d b Hadd).
  - exact (ean_order_transitive M classic HM (rho i) d b (IHn d HD i ltac:(lia))
      (ean_add_lower_right M classic HM x d b Hadd)).
Qed.

Theorem epb_delta_bound_ready n p rho c : bounded p -> scoped n p = true ->
  er_term_denote M rho (epb_delta_bound n p) c ->
  epb_delta_ready M rho p c /\ epb_term_eval M rho (epb_delta_bound n p) c c.
Proof.
  intros Hp Hs HC. destruct (er_term_total M A rho (epb_delta_raw_bound n p)) as [r HR].
  destruct (epb_term_bound_complete M classic HM (epb_delta_raw_bound n p) rho r c HR HC)
    as [Hraw Hguard]. split; [|exact Hguard].
  apply (epb_delta_ready_monotone p Hp rho r c (epb_term_eval_bound M _ _ _ _ Hraw)).
  destruct (er_term_total M A rho (epb_seed n)) as [b HB].
  exact (epb_delta_uniform p Hp (epb_delta_height p) n rho rho (epb_seed n) b r
    Hs (Nat.le_refl _) (epb_seed_covers n rho b HB) HB HR).
Qed.

End Bounds.

Print Assumptions epb_delta_uniform.
Print Assumptions epb_seed_covers.
Print Assumptions epb_delta_bound_ready.
