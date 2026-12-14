(** Reverse induction on a bounded interval is derived from the original
    formula-indexed EA induction rule.  The invariant is itself Delta0:
      j <= n -> (P(j) -> forall i <= j, P(i)). *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EANativeInduction EANativeModelLaws EANativeOrder EANativeCodingSyntax.
Unset Implicit Arguments.

Definition ear_reverse_predicate p :=
  Imp (le (Var 0) (Var 1))
    (Imp (ren (up_ren S) p)
      (bounded_forall (Var 0) (ren (up_ren (fun i => S (S i))) p))).

Lemma ear_reverse_delta0 p : delta0b TEA p = true -> delta0b TEA (ear_reverse_predicate p) = true.
Proof.
  intro Hp. apply delta0b_correct in Hp as [Wp Bp]. apply delta0b_correct. split.
  - unfold ear_reverse_predicate, bounded_forall. cbn [formula_wf].
    rewrite !formula_wf_ren, Wp. reflexivity.
  - apply B_Imp; [apply B_Rel2 |]. apply B_Imp; [now apply bounded_ren |].
    apply bounded_forall_bounded. now apply bounded_ren.
Qed.

Section ReverseInduction.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let Base := ean_model_base_laws M classic HM.

Lemma ear_reverse_denote p rho n j :
  er_formula_denote M (er_extend M j (er_extend M n rho)) (ear_reverse_predicate p) <->
  (er_order M j n -> er_formula_denote M (er_extend M j rho) p ->
    forall i, er_order M i j -> er_formula_denote M (er_extend M i rho) p).
Proof.
  unfold ear_reverse_predicate.
  change ((er_formula_denote M (er_extend M j (er_extend M n rho)) (le (Var 0) (Var 1)) ->
    er_formula_denote M (er_extend M j (er_extend M n rho)) (ren (up_ren S) p) ->
    er_formula_denote M (er_extend M j (er_extend M n rho))
      (bounded_forall (Var 0) (ren (up_ren (fun i => S (S i))) p))) <->
    (er_order M j n -> er_formula_denote M (er_extend M j rho) p ->
      forall i, er_order M i j -> er_formula_denote M (er_extend M i rho) p)).
  rewrite (ean_le_variables M A), (er_formula_denote_ren M A),
    (enc_bounded_forall_denote M A (er_extend M j (er_extend M n rho)) (Var 0) _ j
      (er_var_eval M A (er_extend M j (er_extend M n rho)) 0)).
  assert (E : er_formula_denote M
    (fun i => er_extend M j (er_extend M n rho) (up_ren S i)) p <->
    er_formula_denote M (er_extend M j rho) p).
  { apply er_formula_valuation_proper; [exact A |]. intros [|i]; apply er_eq_refl, A. }
  rewrite E.
  assert (F : forall i, er_formula_denote M (er_extend M i (er_extend M j (er_extend M n rho)))
    (ren (up_ren (fun k => S (S k))) p) <-> er_formula_denote M (er_extend M i rho) p).
  { intro i. rewrite (er_formula_denote_ren M A). apply er_formula_valuation_proper; [exact A |].
    intros [|k]; apply er_eq_refl, A. }
  setoid_rewrite F. reflexivity.
Qed.

Theorem ean_formula_reverse_induction p rho n : delta0b TEA p = true ->
  er_formula_denote M (er_extend M n rho) p ->
  (forall j sj, er_order M j n -> er_successor M j sj -> er_order M sj n ->
    er_formula_denote M (er_extend M sj rho) p -> er_formula_denote M (er_extend M j rho) p) ->
  forall i, er_order M i n -> er_formula_denote M (er_extend M i rho) p.
Proof.
  intros Hp Hn Hstep.
  assert (EP : forall x y, er_equality M x y ->
    (er_formula_denote M (er_extend M x rho) p <-> er_formula_denote M (er_extend M y rho) p)).
  { intros x y E. apply er_formula_valuation_proper; [exact A |].
    intros [|i]; [exact E |apply er_eq_refl, A]. }
  assert (HI : forall j, er_order M j n -> er_formula_denote M (er_extend M j rho) p ->
    forall i, er_order M i j -> er_formula_denote M (er_extend M i rho) p).
  { apply (ean_definable_induction M classic HM (fun j => er_order M j n ->
      er_formula_denote M (er_extend M j rho) p ->
      forall i, er_order M i j -> er_formula_denote M (er_extend M i rho) p)).
    - exists (ear_reverse_predicate p), (er_extend M n rho). split.
      + now apply ear_reverse_delta0.
      + apply ear_reverse_denote.
    - intros z Hz Hzn Hpz i Hiz. apply (proj2 (EP i z
        (proj1 (erb_order_zero M Base i z Hz) Hiz))), Hpz.
    - intros j sj Hsj IH Hsjn Hpsj i Hisj.
      destruct (proj1 (erb_order_successor M Base i j sj Hsj) Hisj) as [Hij |Ei].
      + assert (Hjn : er_order M j n) by (exact (ean_order_transitive M classic HM j sj n
          (ean_successor_le M classic HM j sj Hsj) Hsjn)).
        exact (IH Hjn (Hstep j sj Hjn Hsj Hsjn Hpsj) i Hij).
      + exact (proj2 (EP i sj Ei) Hpsj). }
  exact (HI n (ean_order_reflexive M classic HM n) Hn).
Qed.

Theorem ean_bounded_reverse_induction (P : er_carrier M -> Prop) n :
  ean_bounded_definable M P -> P n ->
  (forall j sj, er_order M j n -> er_successor M j sj -> er_order M sj n -> P sj -> P j) ->
  forall i, er_order M i n -> P i.
Proof.
  intros [p [rho [Hp HE]]] Hn Hstep i Hi. apply (proj1 (HE i)).
  apply (ean_formula_reverse_induction p rho n Hp (proj2 (HE n) Hn)); [|exact Hi].
  intros j sj Hj Hsj Hsjn H. apply (proj2 (HE j)), (Hstep j sj Hj Hsj Hsjn), (proj1 (HE sj)), H.
Qed.

End ReverseInduction.

Print Assumptions ear_reverse_delta0.
Print Assumptions ean_formula_reverse_induction.
Print Assumptions ean_bounded_reverse_induction.
