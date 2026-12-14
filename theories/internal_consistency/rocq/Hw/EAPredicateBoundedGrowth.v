(** A compact uniform majorant for bounded relationalization. One growth
    step dominates successor, addition, multiplication and exponentiation
    of arguments below the old bound. Its syntax contains that bound once. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia Setoid Morphisms.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeTermAlgebra EANativeTermOrder EANativeOrder EANativeAdditionOrder
  EANativeMultiplication EANativeExponent EANativeCodingAlgebra
  SumRelationalSemantics EAPredicateBoundedTermSemantics.
Unset Implicit Arguments.

Definition epb_grow t := exp2 (exp2 (succ t)).
Fixpoint epb_iter n t := match n with 0 => t | S k => epb_grow (epb_iter k t) end.
Definition epb_grows M b c := exists s e,
  er_successor M b s /\ er_exponent M s e /\ er_exponent M e c.

Lemma epb_grow_eval M rho t c :
  er_term_denote M rho (epb_grow t) c <->
  exists b, er_term_denote M rho t b /\ epb_grows M b c.
Proof.
  unfold epb_grow, exp2, succ, epb_grows. cbn [er_term_denote er_unary].
  split.
  - intros [e [[s [[b [Hb Hs]] He]] Hc]]. exists b. split; [exact Hb|]. exists s,e. auto.
  - intros [b [Hb [s [e [Hs [He Hc]]]]]]. exists e. split; [|exact Hc].
    exists s. split; [|exact He]. exists b. auto.
Qed.

Lemma epb_iter_add m n t : epb_iter (m+n) t = epb_iter m (epb_iter n t).
Proof. induction m; cbn; congruence. Qed.

Section Growth.
Context (M : ea_rel_structure) (classic : sum_classical) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma epb_exp_lower rho t : ent_order M A rho t (exp2 t).
Proof.
  eapply (ent_order_transitive M classic HM rho t (succ t)).
  - apply ent_order_step, ent_order_reflexive; assumption.
  - apply ent_exp_index_successor; assumption.
Qed.
Lemma epb_double_exp_lower rho t : ent_order M A rho (add t t) (exp2 (succ t)).
Proof.
  setoid_rewrite (ent_exp_successor M HM rho t).
  apply (ent_add_monotone M classic HM); apply epb_exp_lower.
Qed.
Lemma epb_exp_growth rho t : ent_order M A rho (exp2 t) (epb_grow t).
Proof.
  apply (ent_exp_monotone M classic HM). eapply (ent_order_transitive M classic HM rho t (succ t)).
  - apply ent_order_step, ent_order_reflexive; assumption.
  - apply epb_exp_lower.
Qed.
Lemma epb_succ_growth rho t : ent_order M A rho (succ t) (epb_grow t).
Proof.
  eapply (ent_order_transitive M classic HM rho (succ t) (exp2 t));
    [apply ent_exp_index_successor; assumption|apply epb_exp_growth].
Qed.
Lemma epb_add_growth rho t : ent_order M A rho (add t t) (epb_grow t).
Proof.
  eapply (ent_order_transitive M classic HM rho (add t t) (exp2 (succ t)));
    [apply epb_double_exp_lower|apply epb_exp_lower].
Qed.
Lemma epb_mul_growth rho t : ent_order M A rho (mul t t) (epb_grow t).
Proof.
  eapply (ent_order_transitive M classic HM rho (mul t t) (mul (exp2 t) (exp2 t))).
  - eapply (ent_order_transitive M classic HM rho (mul t t) (mul (exp2 t) t)).
    + apply (ent_mul_monotone_right M classic HM), epb_exp_lower.
    + apply (ent_mul_monotone_left M classic HM), epb_exp_lower.
  - setoid_rewrite <- (ent_exp_add M classic HM rho t t).
    apply (ent_exp_monotone M classic HM), epb_double_exp_lower.
Qed.

Lemma epb_growth_lower b c : epb_grows M b c -> er_order M b c.
Proof.
  intro H. pose (rho := fun _ : nat => b).
  assert (HC : er_term_denote M rho (epb_grow (Var 0)) c).
  { apply (proj2 (epb_grow_eval M rho (Var 0) c)). exists b.
    split; [apply er_var_eval, A|exact H]. }
  apply (proj1 (er_le_values M A rho (Var 0) (epb_grow (Var 0)) b c
    (er_var_eval M A rho 0) HC)).
  eapply (ent_order_transitive M classic HM rho (Var 0) (exp2 (Var 0)));
    [apply epb_exp_lower|apply epb_exp_growth].
Qed.

Lemma epb_growth_unary f a v b c : er_order M a b -> er_unary M f a v ->
  epb_grows M b c -> er_order M v c.
Proof.
  intros Hab Hv Hg. pose (rho := fun i => match i with 0 => a | _ => b end).
  assert (Horder : ent_order M A rho (Var 0) (Var 1)).
  { exact (proj2 (er_le_values M A rho (Var 0) (Var 1) a b
      (er_var_eval M A rho 0) (er_var_eval M A rho 1)) Hab). }
  assert (HC : er_term_denote M rho (epb_grow (Var 1)) c).
  { apply (proj2 (epb_grow_eval M rho (Var 1) c)). exists b.
    split; [apply er_var_eval, A|exact Hg]. }
  destruct f.
  - apply (proj1 (er_le_values M A rho (succ (Var 0)) (epb_grow (Var 1)) v c
      (er_fn1_eval M rho 0 (Var 0) a v (er_var_eval M A rho 0) Hv) HC)).
    eapply (ent_order_transitive M classic HM rho (succ (Var 0)) (succ (Var 1)));
      [now apply (proj2 (ent_successor_order M classic HM rho (Var 0) (Var 1)))|
       apply epb_succ_growth].
  - apply (proj1 (er_le_values M A rho (exp2 (Var 0)) (epb_grow (Var 1)) v c
      (er_fn1_eval M rho 1 (Var 0) a v (er_var_eval M A rho 0) Hv) HC)).
    eapply (ent_order_transitive M classic HM rho (exp2 (Var 0)) (exp2 (Var 1)));
      [now apply (ent_exp_monotone M classic HM)|apply epb_exp_growth].
Qed.

Lemma epb_growth_binary f a d v b c : er_order M a b -> er_order M d b ->
  er_binary M f a d v -> epb_grows M b c -> er_order M v c.
Proof.
  intros Hab Hdb Hv Hg.
  pose (rho := fun i => match i with 0 => a | 1 => d | _ => b end).
  assert (Ha : ent_order M A rho (Var 0) (Var 2)).
  { exact (proj2 (er_le_values M A rho (Var 0) (Var 2) a b
      (er_var_eval M A rho 0) (er_var_eval M A rho 2)) Hab). }
  assert (Hd : ent_order M A rho (Var 1) (Var 2)).
  { exact (proj2 (er_le_values M A rho (Var 1) (Var 2) d b
      (er_var_eval M A rho 1) (er_var_eval M A rho 2)) Hdb). }
  assert (HC : er_term_denote M rho (epb_grow (Var 2)) c).
  { apply (proj2 (epb_grow_eval M rho (Var 2) c)). exists b.
    split; [apply er_var_eval, A|exact Hg]. }
  destruct f.
  - apply (proj1 (er_le_values M A rho (add (Var 0) (Var 1)) (epb_grow (Var 2)) v c
      (er_fn2_eval M rho 0 (Var 0) (Var 1) a d v
        (er_var_eval M A rho 0) (er_var_eval M A rho 1) Hv) HC)).
    eapply (ent_order_transitive M classic HM rho (add (Var 0) (Var 1)) (add (Var 2) (Var 2)));
      [now apply (ent_add_monotone M classic HM)|apply epb_add_growth].
  - apply (proj1 (er_le_values M A rho (mul (Var 0) (Var 1)) (epb_grow (Var 2)) v c
      (er_fn2_eval M rho 1 (Var 0) (Var 1) a d v
        (er_var_eval M A rho 0) (er_var_eval M A rho 1) Hv) HC)).
    eapply (ent_order_transitive M classic HM rho (mul (Var 0) (Var 1)) (mul (Var 2) (Var 2))).
    + eapply (ent_order_transitive M classic HM rho (mul (Var 0) (Var 1)) (mul (Var 2) (Var 1)));
        [now apply (ent_mul_monotone_right M classic HM)|now apply (ent_mul_monotone_left M classic HM)].
    + apply epb_mul_growth.
Qed.

Lemma epb_iter_lower n tau t b c : er_term_denote M tau t b ->
  er_term_denote M tau (epb_iter n t) c -> er_order M b c.
Proof.
  revert c. induction n; intros c Hb HC; cbn [epb_iter] in HC.
  - apply (proj2 (er_order_proper M A b c c c
      (er_term_unique M A tau t b c Hb HC) (er_eq_refl M A c))).
    apply ean_order_reflexive; assumption.
  - apply epb_grow_eval in HC as [d [HD HG]].
    exact (ean_order_transitive M classic HM b d c (IHn d Hb HD) (epb_growth_lower d c HG)).
Qed.

End Growth.

Print Assumptions epb_growth_unary.
Print Assumptions epb_growth_binary.
Print Assumptions epb_iter_lower.
