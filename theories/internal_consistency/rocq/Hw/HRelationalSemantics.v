(** Choice-free H semantics.  The generic relational FOL evaluator is reused:
    its unary symbol zero is V-bar and its binary relation zero is membership.
    All three set axioms below are the unchanged H schemas. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Hilbert Theories EARelationalSemantics
  EARelationalModelLaws EANativeCodingSyntax.
Unset Implicit Arguments.

Definition hr_subset M a b := forall x, er_order M x a -> er_order M x b.

Record hr_model (M : ea_rel_structure) : Prop := {
  hr_algebra : er_algebra M;
  hr_extensionality : forall a b,
    (forall x, er_order M x a <-> er_order M x b) -> er_equality M a b;
  hr_separation : forall p rho a, formula_wf TH p = true ->
    exists b, forall x, er_order M x b <->
      er_order M x a /\ er_formula_denote M (er_extend M x rho) p;
  hr_hierarchy : forall a b v, er_successor M a v ->
    (er_order M b v <-> exists x u,
      er_order M x a /\ er_successor M x u /\ hr_subset M b u)
}.

Section SetAxiomSemantics.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (A : er_algebra M).

Theorem hr_subset_denote rho ta tb a b :
  er_term_denote M rho ta a -> er_term_denote M rho tb b ->
  (er_formula_denote M rho (subset ta tb) <-> hr_subset M a b).
Proof.
  intros Ha Hb. unfold subset, hr_subset.
  change ((forall x, er_formula_denote M (er_extend M x rho)
    (mem (Var 0) (ren_term S ta)) -> er_formula_denote M (er_extend M x rho)
    (mem (Var 0) (ren_term S tb))) <->
    (forall x, er_order M x a -> er_order M x b)).
  assert (E : forall x t v, er_term_denote M rho t v ->
    (er_formula_denote M (er_extend M x rho) (mem (Var 0) (ren_term S t)) <->
      er_order M x v)).
  { intros x t v Hv. exact (er_le_values M A (er_extend M x rho)
      (Var 0) (ren_term S t) x v (er_var_eval M A (er_extend M x rho) 0)
      (proj2 (enc_term_lift M rho t x v) Hv)). }
  setoid_rewrite (fun x => E x ta a Ha). setoid_rewrite (fun x => E x tb b Hb).
  reflexivity.
Qed.

Theorem hr_extensionality_sound (HM : hr_model M) rho ta tb :
  er_formula_denote M rho (extensionality_formula ta tb).
Proof.
  destruct (er_term_total M A rho ta) as [a Ha], (er_term_total M A rho tb) as [b Hb].
  unfold extensionality_formula. apply (proj2 (er_iff_denote M classic rho _ _)).
  rewrite (er_eq_values M A rho ta tb a b Ha Hb).
  assert (E : forall x, er_formula_denote M (er_extend M x rho)
    (Iff (mem (Var 0) (ren_term S ta)) (mem (Var 0) (ren_term S tb))) <->
    (er_order M x a <-> er_order M x b)).
  { intro x. rewrite (er_iff_denote M classic),
      (er_le_values M A (er_extend M x rho) (Var 0) (ren_term S ta) x a
        (er_var_eval M A (er_extend M x rho) 0) (proj2 (enc_term_lift M rho ta x a) Ha)),
      (er_le_values M A (er_extend M x rho) (Var 0) (ren_term S tb) x b
        (er_var_eval M A (er_extend M x rho) 0) (proj2 (enc_term_lift M rho tb x b) Hb)).
    reflexivity. }
  change (er_equality M a b <-> forall x, er_formula_denote M (er_extend M x rho)
    (Iff (mem (Var 0) (ren_term S ta)) (mem (Var 0) (ren_term S tb)))).
  setoid_rewrite E. split.
  - intros Hab x. exact (er_order_proper M A x x a b (er_eq_refl M A x) Hab).
  - apply hr_extensionality, HM.
Qed.

Theorem hr_separation_sound (HM : hr_model M) rho ta p :
  formula_wf TH p = true -> er_formula_denote M rho (separation_formula ta p).
Proof.
  intro Hp. destruct (er_term_total M A rho ta) as [a Ha].
  destruct (hr_separation M HM p rho a Hp) as [b Hb].
  unfold separation_formula. apply (proj2 (er_ex_denote M classic rho _)).
  exists b. intro x. apply (proj2 (er_iff_denote M classic _ _ _)).
  rewrite (er_and_denote M classic),
    (er_le_values M A (er_extend M x (er_extend M b rho)) (Var 0) (Var 1) x b
      (er_var_eval M A (er_extend M x (er_extend M b rho)) 0)
      (er_var_eval M A (er_extend M x (er_extend M b rho)) 1)).
  assert (Hat : er_term_denote M (er_extend M x (er_extend M b rho))
    (ren_term (fun j => S (S j)) ta) a).
  { apply (proj2 (er_term_denote_ren M _ _ ta a)). exact Ha. }
  rewrite (er_le_values M A (er_extend M x (er_extend M b rho))
    (Var 0) (ren_term (fun j => S (S j)) ta) x a
    (er_var_eval M A (er_extend M x (er_extend M b rho)) 0) Hat),
    (er_formula_denote_ren M A _ (up_ren S) p).
  rewrite (er_formula_valuation_proper M A p
    (fun j => er_extend M x (er_extend M b rho) (up_ren S j))
    (er_extend M x rho) ltac:(intros [|j]; cbn; apply er_eq_refl, A)).
  exact (Hb x).
Qed.

Theorem hr_hierarchy_body_denote rho ta tb a b :
  er_term_denote M rho ta a -> er_term_denote M rho tb b ->
  (er_formula_denote M rho
    (Ex (And (mem (Var 0) (ren_term S ta)) (subset (ren_term S tb) (vh (Var 0))))) <->
    exists x u, er_order M x a /\ er_successor M x u /\ hr_subset M b u).
Proof.
  intros Ha Hb. rewrite (er_ex_denote M classic).
  assert (E : forall x, er_formula_denote M (er_extend M x rho)
    (And (mem (Var 0) (ren_term S ta)) (subset (ren_term S tb) (vh (Var 0)))) <->
    exists u, er_order M x a /\ er_successor M x u /\ hr_subset M b u).
  { intro x. destruct (er_unary_total M A 0 x) as [u Hu].
    rewrite (er_and_denote M classic),
      (er_le_values M A (er_extend M x rho) (Var 0) (ren_term S ta) x a
        (er_var_eval M A (er_extend M x rho) 0) (proj2 (enc_term_lift M rho ta x a) Ha)),
      (hr_subset_denote (er_extend M x rho) (ren_term S tb) (vh (Var 0)) b u
        (proj2 (enc_term_lift M rho tb x b) Hb)
        (er_fn1_eval M (er_extend M x rho) 0 (Var 0) x u
          (er_var_eval M A (er_extend M x rho) 0) Hu)).
    split; [intros [Hxa Hbu]; exists u; auto|].
    intros [v [Hxa [Hv Hbv]]]. split; [exact Hxa|].
    intros y Hy. exact (proj1 (er_order_proper M A y y v u (er_eq_refl M A y)
      (er_unary_unique M A 0 x v u Hv Hu)) (Hbv y Hy)). }
  setoid_rewrite E. reflexivity.
Qed.

Theorem hr_hierarchy_sound (HM : hr_model M) rho ta tb :
  er_formula_denote M rho (hierarchy_formula ta tb).
Proof.
  destruct (er_term_total M A rho ta) as [a Ha], (er_term_total M A rho tb) as [b Hb],
    (er_unary_total M A 0 a) as [v Hv].
  unfold hierarchy_formula. apply (proj2 (er_iff_denote M classic rho _ _)).
  rewrite (er_le_values M A rho tb (vh ta) b v Hb (er_fn1_eval M rho 0 ta a v Ha Hv)),
    (hr_hierarchy_body_denote rho ta tb a b Ha Hb).
  exact (hr_hierarchy M HM a b v Hv).
Qed.

End SetAxiomSemantics.

Lemma hr_separation_language a p :
  formula_wf TH (separation_formula a p) = true -> formula_wf TH p = true.
Proof.
  unfold separation_formula. cbn [formula_wf Ex And Iff mem term_wf].
  rewrite !formula_wf_ren, !term_wf_ren, !andb_true_iff. tauto.
Qed.

Theorem hr_raw_axiom_sound M (classic : forall P : Prop, ~~P -> P)
    (HM : hr_model M) tag p : raw_axiom TH tag = Some p ->
  formula_wf TH p = true -> forall rho, er_formula_denote M rho p.
Proof.
  pose (A := hr_algebra M HM).
  destruct tag; cbn [raw_axiom is_ea is_h is_hfinite guard]; intro H;
    try discriminate; inversion H; subst p; clear H; intros Hp rho.
  - cbn. tauto.
  - cbn. tauto.
  - cbn. intros H1 H2. apply classic. intro Hnp. exact (H1 Hnp H2).
  - cbn. intros H1 H2 x. apply H1, H2.
  - cbn. intros Hq x. apply (proj2 (er_formula_denote_ren M A (er_extend M x rho) S _)), Hq.
  - cbn. apply er_instantiate, A.
  - apply er_eq_reflexive, A.
  - cbn [er_formula_denote]. apply er_eq_euclidean, A.
  - cbn [er_formula_denote]. apply er_fn1_congruence, A.
  - cbn [er_formula_denote]. apply er_fn2_congruence, A.
  - cbn [er_formula_denote]. intros _. apply (proj2 (er_iff_denote M classic rho _ _)). reflexivity.
  - cbn [er_formula_denote]. intros H1 H2. apply (proj2 (er_iff_denote M classic rho _ _)).
    exact (er_rel2_congruence M A rho r a b c d H1 H2).
  - cbn [er_formula_denote]. intros _ _ _. apply (proj2 (er_iff_denote M classic rho _ _)). reflexivity.
  - exact (hr_extensionality_sound M classic A HM rho a b).
  - exact (hr_separation_sound M classic A HM rho a p0 (hr_separation_language a p0 Hp)).
  - exact (hr_hierarchy_sound M classic A HM rho a b).
Qed.

Theorem hr_axiom_sound M (classic : forall P : Prop, ~~P -> P)
    (HM : hr_model M) tag p : axiom_formula TH tag = Some p ->
  forall rho, er_formula_denote M rho p.
Proof.
  unfold axiom_formula. destruct (raw_axiom TH tag) as [q|] eqn:Hq; [|discriminate].
  intro H. apply guard_some in H as [Hw E]. subst p.
  exact (hr_raw_axiom_sound M classic HM tag q Hq Hw).
Qed.

Theorem hr_provable_sound M (classic : forall P : Prop, ~~P -> P)
    (HM : hr_model M) p : Provable TH p -> forall rho, er_formula_denote M rho p.
Proof.
  intro H. induction H; intro rho.
  - eapply hr_axiom_sound; eauto.
  - exact (IHderives1 rho (IHderives2 rho)).
  - intros x. apply IHderives.
Qed.

Theorem hr_checked_sound M (classic : forall P : Prop, ~~P -> P)
    (HM : hr_model M) d p : check_proof TH d p = true ->
  forall rho, er_formula_denote M rho p.
Proof. intro H. apply hr_provable_sound; [exact classic|exact HM|].
  now apply object_checker_sound in H. Qed.

Print Assumptions hr_subset_denote.
Print Assumptions hr_separation_sound.
Print Assumptions hr_hierarchy_sound.
Print Assumptions hr_provable_sound.
Print Assumptions hr_checked_sound.
