(** Exact semantics and total bounded witnesses for predicate term graphs. *)
From Hw Require Import Syntax Theories ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeCodingAlgebra
  SumRelationalSemantics EAPredicateNormalization EAPredicateBoundedTerms.
Unset Implicit Arguments.

Fixpoint epb_term_eval M rho (t : term) C v : Prop :=
  er_order M v C /\
    match t with
    | Var i => er_equality M (rho i) v
    | Fn0 _ => er_zero M v
    | Fn1 f a => exists x, epb_term_eval M rho a C x /\ er_unary M f x v
    | Fn2 f a b => exists x y,
        epb_term_eval M rho a C x /\ epb_term_eval M rho b C y /\ er_binary M f x y v
    end.

Lemma epb_term_eval_bound M rho t C v : epb_term_eval M rho t C v -> er_order M v C.
Proof. destruct t; exact (fun H => proj1 H). Qed.

Lemma epb_bounded_exists_full M (classic : sum_classical) rho cap p :
  sum_rel_denote M (fun _ => True) rho (bounded_exists (Var cap) p) <->
  exists x, er_order M x (rho cap) /\ sum_rel_denote M (fun _ => True) (er_extend M x rho) p.
Proof.
  cbn [bounded_exists sum_rel_denote le ren_term sum_rel_term er_extend]. split.
  - intro H. apply classic. intro Hnone. apply H. intros x _ Hx HP. apply Hnone. exists x. auto.
  - intros [x [Hx HP]] H. exact (H x I Hx HP).
Qed.

Theorem epb_term_graph_denote M (classic : sum_classical) t f out cap rho :
  sum_rel_denote M (fun _ => True) rho (epb_term_graph t f out cap) <->
  epb_term_eval M (fun i => rho (f i)) t (rho cap) (rho out).
Proof.
  revert f out cap rho. induction t; intros f out cap rho; cbn [epb_term_graph];
    rewrite (sum_rel_and M classic).
  - reflexivity.
  - reflexivity.
  - rewrite (epb_bounded_exists_full M classic).
    setoid_rewrite (sum_rel_and M classic). setoid_rewrite IHt.
    cbn [le sum_rel_denote sum_rel_term er_extend epn_lift_slots epb_term_eval].
    pose proof (epb_term_eval_bound M (fun i => rho (f i)) t (rho cap)) as HB.
    destruct n; cbn [er_unary]; firstorder.
  - rewrite (epb_bounded_exists_full M classic).
    setoid_rewrite (epb_bounded_exists_full M classic).
    repeat setoid_rewrite (sum_rel_and M classic).
    setoid_rewrite IHt1. setoid_rewrite IHt2.
    cbn [le sum_rel_denote sum_rel_term er_extend epn_lift_slots epb_term_eval].
    pose proof (epb_term_eval_bound M (fun i => rho (f i)) t1 (rho cap)) as HB1.
    pose proof (epb_term_eval_bound M (fun i => rho (f i)) t2 (rho cap)) as HB2.
    destruct n; cbn [er_binary]; firstorder.
Qed.

Theorem epb_term_eval_sound M t rho C v : epb_term_eval M rho t C v -> er_term_denote M rho t v.
Proof.
  revert rho C v. induction t; intros rho C v [_ H]; [exact H|exact H| |].
  - destruct H as [x [Hx Hf]]. exists x. split; [eapply IHt; exact Hx|exact Hf].
  - destruct H as [x [y [Hx [Hy Hf]]]]. exists x,y.
    split; [eapply IHt1; exact Hx|]. split; [eapply IHt2; exact Hy|exact Hf].
Qed.

Lemma epb_term_eval_output_proper M (A : er_algebra M) rho t C x y : er_equality M x y ->
  (epb_term_eval M rho t C x <-> epb_term_eval M rho t C y).
Proof.
  intro E. destruct t; cbn [epb_term_eval];
    rewrite (er_order_proper M A x y C C E (er_eq_refl M A C)).
  - split; intros [HC H]; split; [exact HC| |exact HC|].
    + exact (er_eq_trans M A _ x y H E).
    + exact (er_eq_trans M A _ y x H (er_eq_sym M A x y E)).
  - now rewrite (er_zero_proper M A x y E).
  - assert (F : forall v, er_unary M n v x <-> er_unary M n v y)
      by (intro v; exact (er_unary_proper M A n v v x y (er_eq_refl M A v) E)).
    setoid_rewrite F. reflexivity.
  - assert (F : forall v u, er_binary M n v u x <-> er_binary M n v u y)
      by (intros v u; exact (er_binary_proper M A n v v u u x y
        (er_eq_refl M A v) (er_eq_refl M A u) E)).
    setoid_rewrite F. reflexivity.
Qed.

Section TermBounds.
Context (M : ea_rel_structure) (classic : sum_classical) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem epb_term_eval_monotone t rho C D v : er_order M C D ->
  epb_term_eval M rho t C v -> epb_term_eval M rho t D v.
Proof.
  revert rho C D v. induction t; intros rho C D v HCD [Hv H];
    split; try exact (ean_order_transitive M classic HM v C D Hv HCD).
  - exact H.
  - exact H.
  - destruct H as [x [Hx Hf]]. exists x. split; [eapply IHt; eassumption|exact Hf].
  - destruct H as [x [y [Hx [Hy Hf]]]]. exists x,y.
    split; [eapply IHt1; eassumption|]. split; [eapply IHt2; eassumption|exact Hf].
Qed.

Theorem epb_term_bound_witness t rho v : er_term_denote M rho t v ->
  exists C, er_term_denote M rho (epb_term_bound t) C /\
    epb_term_eval M rho t C v /\ epb_term_eval M rho (epb_term_bound t) C C.
Proof.
  revert rho v. induction t; intros rho v Ht.
  - exists v. split; [exact Ht|]. split; split; assumption || apply (ean_order_reflexive M classic HM).
  - exists v. split; [exact Ht|]. split; split; assumption || apply (ean_order_reflexive M classic HM).
  - destruct Ht as [x [Hx Hf]]. destruct (IHt rho x Hx) as [B [HB [Htx HBB]]].
    destruct (er_binary_total M A 0 v B) as [C HC].
    pose proof (ean_add_lower_left M classic HM v B C HC) as HvC.
    pose proof (ean_add_lower_right M classic HM v B C HC) as HBC.
    assert (Hv : epb_term_eval M rho (Fn1 n t) C v).
    { split; [exact HvC|]. exists x. split; [eapply epb_term_eval_monotone; eassumption|exact Hf]. }
    exists C. split.
    + exact (er_fn2_eval M rho 0 (Fn1 n t) (epb_term_bound t) v B C
        (ex_intro _ x (conj Hx Hf)) HB HC).
    + split; [exact Hv|]. split; [apply ean_order_reflexive; assumption|].
      exists v,B. split; [exact Hv|]. split; [|exact HC].
      exact (epb_term_eval_monotone (epb_term_bound t) rho B C B HBC HBB).
  - destruct Ht as [x [y [Hx [Hy Hf]]]].
    destruct (IHt1 rho x Hx) as [B1 [HB1 [HxB HBB1]]],
      (IHt2 rho y Hy) as [B2 [HB2 [HyB HBB2]]].
    destruct (er_binary_total M A 0 B1 B2) as [S HS],
      (er_binary_total M A 0 v S) as [C HC].
    pose proof (ean_add_lower_left M classic HM v S C HC) as HvC.
    pose proof (ean_add_lower_right M classic HM v S C HC) as HSC.
    pose proof (ean_order_transitive M classic HM B1 S C
      (ean_add_lower_left M classic HM B1 B2 S HS) HSC) as H1C.
    pose proof (ean_order_transitive M classic HM B2 S C
      (ean_add_lower_right M classic HM B1 B2 S HS) HSC) as H2C.
    assert (Hv : epb_term_eval M rho (Fn2 n t1 t2) C v).
    { split; [exact HvC|]. exists x,y.
      split; [exact (epb_term_eval_monotone t1 rho B1 C x H1C HxB)|].
      split; [exact (epb_term_eval_monotone t2 rho B2 C y H2C HyB)|exact Hf]. }
    assert (Hsum : epb_term_eval M rho (add (epb_term_bound t1) (epb_term_bound t2)) C S).
    { split; [exact HSC|]. exists B1,B2.
      split; [exact (epb_term_eval_monotone _ rho B1 C B1 H1C HBB1)|].
      split; [exact (epb_term_eval_monotone _ rho B2 C B2 H2C HBB2)|exact HS]. }
    exists C. split.
    + apply (er_fn2_eval M rho 0 (Fn2 n t1 t2) (add (epb_term_bound t1) (epb_term_bound t2))
        v S C (ex_intro _ x (ex_intro _ y (conj Hx (conj Hy Hf))))).
      * exact (er_fn2_eval M rho 0 _ _ B1 B2 S HB1 HB2 HS).
      * exact HC.
    + split; [exact Hv|]. split; [apply ean_order_reflexive; assumption|].
      exists v,S. auto.
Qed.

Theorem epb_term_bound_complete t rho v C : er_term_denote M rho t v ->
  er_term_denote M rho (epb_term_bound t) C ->
  epb_term_eval M rho t C v /\ epb_term_eval M rho (epb_term_bound t) C C.
Proof.
  intros Hv HC. destruct (epb_term_bound_witness t rho v Hv) as [B [HB [HvB HBB]]].
  pose proof (er_term_unique M A rho (epb_term_bound t) B C HB HC) as E.
  assert (HBC : er_order M B C).
  { exact (proj2 (er_order_proper M A B C C C E (er_eq_refl M A C))
      (ean_order_reflexive M classic HM C)). }
  split; [exact (epb_term_eval_monotone t rho B C v HBC HvB)|].
  apply (proj1 (epb_term_eval_output_proper M A rho (epb_term_bound t) C B C E)).
  exact (epb_term_eval_monotone (epb_term_bound t) rho B C B HBC HBB).
Qed.

End TermBounds.

Print Assumptions epb_term_graph_denote.
Print Assumptions epb_term_bound_witness.
Print Assumptions epb_term_bound_complete.
