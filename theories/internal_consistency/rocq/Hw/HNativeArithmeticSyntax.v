(** Exact interpretation of the bounded natural-iteration fragments occurring
    in the original full-NAT multiplication and exponentiation formulas. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidScopedSemantics
  HFullNatGraphs HNativeFullNatSyntax HNativeBoundedGraphs HNativeIteration.
Import ListNotations.
Unset Implicit Arguments.

Definition hnas_fixed_step_template step :=
  h_instance step [Var 4;Var 0;Var 1;Var 2;Var 3].

Theorem hnas_base_eval M rho base a c : scoped 2 base = true ->
  (hnb_eval2 M rho base a c <-> hs_template_denote M [a;c] base).
Proof.
  intro Hb. unfold hnb_eval2, hs_template_denote.
  apply (hs_formula_denote_ext_scoped M 2); [exact Hb|].
  intros [|[|i]] Hi; cbn [hs_extend hs_slots nth]; try reflexivity; lia.
Qed.
Theorem hnas_fixed_step_eval M h step a n q c : scoped 5 step = true ->
  (hnb_eval4 M (fun _ => h) (hnas_fixed_step_template step) a n q c <->
    hs_template_denote M [h;a;n;q;c] step).
Proof.
  intro Hs. unfold hnb_eval4, hnas_fixed_step_template.
  rewrite (hs_instance_slots_denote M _ step [Var 4;Var 0;Var 1;Var 2;Var 3] Hs).
  cbn [map hs_term_denote hs_extend]. reflexivity.
Qed.

Local Opaque h_relation_formula hns_rec_apply2 hns_eval4_fixed hns_nat.

Theorem hnas_iter_rec_denote M (classic : h_classical) (HM : hs_model M)
    rho base step : scoped 2 base = true -> scoped 5 step = true ->
  (hs_formula_denote M rho (hns_iter_rec_template base step) <->
    hni_rec M (rho 0) (fun _ => rho 1) base (hnas_fixed_step_template step) (rho 2)).
Proof.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  intros Hb Hs. unfold hns_iter_rec_template, hni_rec, hni_step_value.
  setoid_rewrite (hnas_base_eval M _ base _ _ Hb).
  setoid_rewrite (hnas_fixed_step_eval M _ step _ _ _ _ Hs).
  repeat first [progress setoid_rewrite (hnb_relation_formula_denote M classic)
    |progress setoid_rewrite (hns_nat_denote M classic)
    |progress setoid_rewrite (hns_rec_apply2_denote M classic HM _ base (Var 2) (Var 0) Hb)
    |progress setoid_rewrite (hns_eval4_fixed_denote M classic HM _ step
      (Var 6) (Var 4) (Var 1) (Var 0) (Var 2) Hs)
    |progress setoid_rewrite (hss_successor_denote M classic)
    |progress setoid_rewrite hss_empty_denote
    |progress setoid_rewrite hss_denote_mem
    |progress setoid_rewrite all_law
    |progress setoid_rewrite (hss_denote_iff M classic)
    |progress setoid_rewrite (hss_denote_and M classic)
    |progress setoid_rewrite (hss_denote_or M classic)
    |progress setoid_rewrite (hss_denote_ex M classic)].
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hnas_mul_base_scoped : scoped 2 hns_mul_base_template = true.
Proof. reflexivity. Qed.
Theorem hnas_exp_base_scoped : scoped 2 hns_exp_base_template = true.
Proof. reflexivity. Qed.
Theorem hnas_mul_step_scoped : scoped 5 hns_mul_step_template = true.
Proof. reflexivity. Qed.
Theorem hnas_exp_step_scoped : scoped 5 hns_exp_step_template = true.
Proof. reflexivity. Qed.
Theorem hnas_mul_rec_scoped :
  scoped 3 (hns_iter_rec_template hns_mul_base_template hns_mul_step_template) = true.
Proof. reflexivity. Qed.
Theorem hnas_exp_rec_scoped :
  scoped 3 (hns_iter_rec_template hns_exp_base_template hns_exp_step_template) = true.
Proof. reflexivity. Qed.

Theorem hnas_mul_rec_instance_denote M (classic : h_classical) (HM : hs_model M)
    rho d h f :
  (hs_formula_denote M rho
    (h_instance (hns_iter_rec_template hns_mul_base_template hns_mul_step_template) [d;h;f]) <->
    hni_rec M (hs_term_denote M rho d) (fun _ => hs_term_denote M rho h)
      hns_mul_base_template (hnas_fixed_step_template hns_mul_step_template)
      (hs_term_denote M rho f)).
Proof.
  rewrite (hs_instance_slots_denote M _ _ [d;h;f] hnas_mul_rec_scoped).
  unfold hs_template_denote. rewrite (hnas_iter_rec_denote M classic HM _ _ _
    hnas_mul_base_scoped hnas_mul_step_scoped).
  cbn [map hs_slots nth]. reflexivity.
Qed.
Theorem hnas_exp_rec_instance_denote M (classic : h_classical) (HM : hs_model M)
    rho d h f :
  (hs_formula_denote M rho
    (h_instance (hns_iter_rec_template hns_exp_base_template hns_exp_step_template) [d;h;f]) <->
    hni_rec M (hs_term_denote M rho d) (fun _ => hs_term_denote M rho h)
      hns_exp_base_template (hnas_fixed_step_template hns_exp_step_template)
      (hs_term_denote M rho f)).
Proof.
  rewrite (hs_instance_slots_denote M _ _ [d;h;f] hnas_exp_rec_scoped).
  unfold hs_template_denote. rewrite (hnas_iter_rec_denote M classic HM _ _ _
    hnas_exp_base_scoped hnas_exp_step_scoped).
  cbn [map hs_slots nth]. reflexivity.
Qed.

Print Assumptions hnas_iter_rec_denote.
Print Assumptions hnas_mul_rec_instance_denote.
Print Assumptions hnas_exp_rec_instance_denote.
