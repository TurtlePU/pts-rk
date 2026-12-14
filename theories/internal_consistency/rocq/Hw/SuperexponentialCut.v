(** Concrete deep syntax for the EA superexponential cut. The bounded graph
    matches ea_superexp_bounds.mm0: width and state bound are the final value,
    and the trace code is bounded by 2^(z*(n+1)). Object-level cut and uniqueness
    proofs are independently supplied by those original-EA MM0 modules. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List NArith.NArith Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs BitAccess ArithmeticSemantics
  ComputationTraces TraceFormulas RelationalInterpretation.
Import ListNotations.
Set Implicit Arguments.
Open Scope N_scope.

Definition tower_relation_formula : formula := Eq (Var 0) (exp2 (Var 1)).
Definition tower_formula (c w n B : term) : formula :=
  trace_formula c w n zero B tower_relation_formula.
Definition bounded_tower_formula (n z : term) : formula :=
  bounded_exists (exp2 (mul z (succ n)))
    (And (tower_formula (Var 0) (ren_term S z) (ren_term S n) (ren_term S z))
      (field_formula (Var 0) (ren_term S z) zero (ren_term S z))).
Definition superexp_cut_formula (n : term) : formula :=
  Ex (bounded_tower_formula (ren_term S n) (Var 0)).
Definition superexp_cut_template : formula := superexp_cut_formula (Var 0).

Theorem tower_formula_bounded c w n B : bounded (tower_formula c w n B).
Proof. apply trace_formula_bounded, B_Eq. Qed.
Theorem tower_formula_language c w n B :
  term_wf TEA c = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA B = true -> formula_wf TEA (tower_formula c w n B) = true.
Proof. intros. apply trace_formula_language; auto. Qed.
Theorem tower_formula_scoped k c w n B :
  scoped_term k c = true -> scoped_term k w = true -> scoped_term k n = true ->
  scoped_term k B = true -> scoped k (tower_formula c w n B) = true.
Proof. intros. apply trace_formula_scoped; auto. Qed.
Theorem tower_formula_ren rho c w n B :
  ren rho (tower_formula c w n B) =
  tower_formula (ren_term rho c) (ren_term rho w) (ren_term rho n) (ren_term rho B).
Proof. unfold tower_formula. rewrite trace_formula_ren. reflexivity. Qed.
Theorem tower_formula_subst sigma c w n B :
  subst sigma (tower_formula c w n B) =
  tower_formula (subst_term sigma c) (subst_term sigma w) (subst_term sigma n) (subst_term sigma B).
Proof. unfold tower_formula. rewrite trace_formula_subst. reflexivity. Qed.

Theorem bounded_tower_formula_bounded n z : bounded (bounded_tower_formula n z).
Proof.
  apply bounded_exists_bounded, arithmetic_bounded_and;
    [apply tower_formula_bounded|apply field_formula_bounded].
Qed.
Theorem bounded_tower_formula_language n z :
  term_wf TEA n = true -> term_wf TEA z = true ->
  formula_wf TEA (bounded_tower_formula n z) = true.
Proof.
  intros Hn Hz. apply bounded_exists_language.
  - cbn [exp2 mul succ term_wf fn1_ok fn2_ok]. now rewrite Hn, Hz.
  - unfold And; cbn [formula_wf].
    rewrite tower_formula_language, field_formula_language; cbn; rewrite ?term_wf_ren; auto.
Qed.
Theorem bounded_tower_formula_delta0 n z :
  term_wf TEA n = true -> term_wf TEA z = true ->
  delta0b TEA (bounded_tower_formula n z) = true.
Proof.
  intros. apply delta0b_correct; split;
    [now apply bounded_tower_formula_language|apply bounded_tower_formula_bounded].
Qed.
Theorem bounded_tower_formula_scoped k n z :
  scoped_term k n = true -> scoped_term k z = true ->
  scoped k (bounded_tower_formula n z) = true.
Proof.
  intros Hn Hz. apply bounded_exists_scoped.
  - cbn [exp2 mul succ scoped_term]. now rewrite Hn, Hz.
  - unfold And; cbn [scoped].
    rewrite tower_formula_scoped, field_formula_scoped; cbn;
      rewrite ?arithmetic_scoped_lift; auto.
Qed.
Theorem bounded_tower_formula_ren rho n z :
  ren rho (bounded_tower_formula n z) =
  bounded_tower_formula (ren_term rho n) (ren_term rho z).
Proof.
  unfold bounded_tower_formula. rewrite bounded_exists_ren.
  cbn [ren And]. rewrite tower_formula_ren, field_formula_ren.
  cbn [ren_term up_ren]. rewrite !arithmetic_ren_lift. reflexivity.
Qed.
Theorem bounded_tower_formula_subst sigma n z :
  subst sigma (bounded_tower_formula n z) =
  bounded_tower_formula (subst_term sigma n) (subst_term sigma z).
Proof.
  unfold bounded_tower_formula. rewrite bounded_exists_subst.
  cbn [subst And]. rewrite tower_formula_subst, field_formula_subst.
  cbn [subst_term up_subst]. rewrite !arithmetic_subst_lift. reflexivity.
Qed.
Theorem superexp_cut_formula_language n : term_wf TEA n = true ->
  formula_wf TEA (superexp_cut_formula n) = true.
Proof.
  intro H. change (formula_wf TEA (bounded_tower_formula (ren_term S n) (Var 0)) = true).
  apply bounded_tower_formula_language; [now rewrite term_wf_ren|reflexivity].
Qed.
Theorem superexp_cut_formula_scoped k n : scoped_term k n = true ->
  scoped k (superexp_cut_formula n) = true.
Proof.
  intro H. change (scoped (S k) (bounded_tower_formula (ren_term S n) (Var 0)) = true).
  apply bounded_tower_formula_scoped; [now rewrite arithmetic_scoped_lift|reflexivity].
Qed.
Theorem superexp_cut_formula_ren rho n :
  ren rho (superexp_cut_formula n) = superexp_cut_formula (ren_term rho n).
Proof.
  unfold superexp_cut_formula, Ex; cbn [ren]. rewrite bounded_tower_formula_ren.
  cbn [ren_term up_ren]. now rewrite arithmetic_ren_lift.
Qed.
Theorem superexp_cut_formula_subst sigma n :
  subst sigma (superexp_cut_formula n) = superexp_cut_formula (subst_term sigma n).
Proof.
  unfold superexp_cut_formula, Ex; cbn [subst]. rewrite bounded_tower_formula_subst.
  cbn [subst_term up_subst]. now rewrite arithmetic_subst_lift.
Qed.

Definition superexp_value (n : nat) : N := iterate (fun x => 2 ^ x) n 0.

Theorem standard_exp_above x : x < 2 ^ x.
Proof. induction x using N.peano_ind; [reflexivity|]. rewrite N.pow_succ_r'. lia. Qed.
Theorem superexp_value_step n : superexp_value (S n) = 2 ^ superexp_value n.
Proof. reflexivity. Qed.
Theorem superexp_value_increasing n m : (n <= m)%nat -> superexp_value n <= superexp_value m.
Proof.
  intro H. induction H; [reflexivity|].
  rewrite superexp_value_step. pose proof (standard_exp_above (superexp_value m)). lia.
Qed.
Theorem tower_states_bounded n :
  Forall (fun x => x <= superexp_value n) (trace_states (fun x => 2 ^ x) n 0).
Proof.
  induction n as [|n IH]; [constructor; [reflexivity|constructor]|].
  rewrite trace_states_succ. constructor; [reflexivity|].
  eapply Forall_impl; [|exact IH]. intros x Hx.
  eapply N.le_trans; [exact Hx|apply superexp_value_increasing; lia].
Qed.
Theorem tower_list_trace n :
  list_trace (fun x y => y = 2 ^ x) (superexp_value n) n 0
    (trace_states (fun x => 2 ^ x) n 0).
Proof.
  unfold list_trace. split; [apply trace_states_length|].
  split; [apply trace_states_initial|]. split; [apply tower_states_bounded|].
  intros. now apply trace_states_transition.
Qed.
Theorem tower_formula_denote rho c w n B :
  formula_denote rho (tower_formula c w n B) <->
  bounded_trace (fun x y => y = 2 ^ x) (term_denote rho B)
    (N.to_nat (term_denote rho w)) (N.to_nat (term_denote rho n)) 0 (term_denote rho c).
Proof.
  unfold tower_formula. rewrite trace_formula_denote by constructor.
  reflexivity.
Qed.

Theorem bounded_tower_formula_denote rho n z :
  formula_denote rho (bounded_tower_formula n z) <->
  exists code, code <= 2 ^ (term_denote rho z * N.succ (term_denote rho n)) /\
    bounded_trace (fun x y => y = 2 ^ x) (term_denote rho z)
      (N.to_nat (term_denote rho z)) (N.to_nat (term_denote rho n)) 0 code /\
    term_denote rho z = field_at (N.to_nat (term_denote rho z)) code 0.
Proof.
  unfold bounded_tower_formula. rewrite bounded_exists_denote.
  - setoid_rewrite bounded_conjunction_denote.
    + setoid_rewrite tower_formula_denote. setoid_rewrite field_formula_access.
      cbn [term_denote exp2 mul succ arithmetic_fn1 arithmetic_fn2].
      setoid_rewrite term_denote_lift. reflexivity.
    + apply tower_formula_bounded.
    + apply field_formula_bounded.
  - intro code. apply bounded_formula_denote_dec.
    apply arithmetic_bounded_and; [apply tower_formula_bounded|apply field_formula_bounded].
Qed.

Theorem bounded_tower_formula_value rho n z :
  formula_denote rho (bounded_tower_formula n z) <->
  term_denote rho z = superexp_value (N.to_nat (term_denote rho n)).
Proof.
  rewrite bounded_tower_formula_denote. split.
  - intros [code [_ [Ht Hz]]]. rewrite Hz.
    rewrite (@bounded_trace_function_field (fun x => 2 ^ x) _ _ _ _ _ 0 Ht) by lia.
    unfold superexp_value. now rewrite Nat.sub_0_r.
  - intro Hz. set (steps := N.to_nat (term_denote rho n)).
    set (value := superexp_value steps).
    set (width := N.to_nat value).
    set (code := pack_fields width (trace_states (fun x => 2 ^ x) steps 0)).
    assert (Hw : value < field_base width).
    { unfold field_base, width. rewrite pow2_to_nat. apply standard_exp_above. }
    assert (Ht : bounded_trace (fun x y => y = 2 ^ x) value width steps 0 code).
    { apply list_trace_pack; [exact Hw|apply tower_list_trace]. }
    exists code. rewrite Hz. change (code <= 2 ^ (value * N.succ (term_denote rho n)) /\
      bounded_trace (fun x y => y = 2 ^ x) value width steps 0 code /\
      value = field_at width code 0).
    split.
    + pose proof (@bounded_trace_capacity _ _ _ _ _ _ Ht) as Hcap.
      unfold pow2 in Hcap. rewrite Nat2N.inj_mul, Nat2N.inj_succ in Hcap.
      unfold width, steps in Hcap. rewrite !N2Nat.id in Hcap. lia.
    + split; [exact Ht|]. symmetry.
      rewrite (@bounded_trace_function_field (fun x => 2 ^ x) _ _ _ _ _ 0 Ht) by lia.
      unfold value, superexp_value. now rewrite Nat.sub_0_r.
Qed.

Theorem superexp_cut_standard_total rho n : formula_denote rho (superexp_cut_formula n).
Proof.
  unfold superexp_cut_formula, Ex. cbn [formula_denote]. intro Hnone.
  apply (Hnone (superexp_value (N.to_nat (term_denote rho n)))).
  apply bounded_tower_formula_value. cbn [term_denote]. now rewrite term_denote_lift.
Qed.

Print Assumptions bounded_tower_formula_delta0.
Print Assumptions bounded_tower_formula_scoped.
Print Assumptions bounded_tower_formula_subst.
Print Assumptions bounded_tower_formula_value.
Print Assumptions superexp_cut_standard_total.
