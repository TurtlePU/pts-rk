(** Bounded arithmetic on finite standard parameters agrees with its
    interpretation in every original EA model.  The external inductions
    describe fixed syntax and fixed finite intervals only; no arbitrary
    predicate induction on the model carrier is used. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith Lia Setoid Morphisms.
From Hw Require Import Syntax Theories ArithmeticSemantics EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EANativeModelLaws EANativeOrder
  EANativeCodingSyntax EANativeTermAlgebra EANativeTermOrder EAAckermannNumerals
  EAProofSyntaxAtoms EAProofNativeAtomsSmall EAProofNativeAtomsValues.
Unset Implicit Arguments.

Lemma enfs_unlift_term t : occurs_term 0 t = false ->
  ren_term S (ren_term Nat.pred t) = t.
Proof.
  induction t as [i|f|f t IH|f t IH u IU]; cbn; intro H.
  - destruct i; [discriminate|reflexivity].
  - reflexivity.
  - now rewrite IH.
  - apply orb_false_iff in H as [Ht Hu]. now rewrite IH, IU.
Qed.

Section FiniteSemantics.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let Base := ean_model_base_laws M classic HM.

Definition enfs_values (rho : er_valuation M) (nu : valuation) :=
  forall i, eaa_index_value M (N.to_nat (nu i)) (rho i).

Lemma enfs_values_extend rho nu x n : enfs_values rho nu ->
  eaa_index_value M (N.to_nat n) x ->
  enfs_values (er_extend M x rho) (extend_valuation n nu).
Proof. intros H Hx [|i]; cbn [er_extend extend_valuation]; auto. Qed.

Theorem enfs_term_small rho nu t : enfs_values rho nu -> term_wf TEA t = true ->
  ent_equal M A rho t (eap_small (N.to_nat (term_denote nu t))).
Proof.
  intros Hvalues. induction t as [i|f|f t IH|f t IH u IU]; intro Hwf.
  - apply (er_eq_same_value M A rho (Var i) _ (rho i)); [apply er_var_eval; exact A|].
    apply (proj2 (eana_small_denote M rho _ _)), Hvalues.
  - destruct f; [apply er_eq_reflexive; exact A|discriminate].
  - apply andb_true_iff in Hwf as [Hf Ht]. specialize (IH Ht).
    destruct f as [|[|f]]; [| |discriminate].
    + cbn [term_denote arithmetic_fn1]. rewrite N2Nat.inj_succ.
      change (ent_equal M A rho (succ t) (succ (eap_small (N.to_nat (term_denote nu t))))).
      apply ent_successor_proper; exact IH.
    + cbn [term_denote arithmetic_fn1]. rewrite N2Nat.inj_pow.
      change (ent_equal M A rho (exp2 t) (eap_small (2 ^ N.to_nat (term_denote nu t)))).
      transitivity (exp2 (eap_small (N.to_nat (term_denote nu t))));
        [apply ent_exponent_proper; exact IH|apply eas_small_exp; exact HM].
  - apply andb_true_iff in Hwf as [Hft Hu]. apply andb_true_iff in Hft as [Hf Ht].
    specialize (IH Ht). specialize (IU Hu). destruct f as [|[|f]]; [| |discriminate].
    + cbn [term_denote arithmetic_fn2]. rewrite N2Nat.inj_add.
      change (ent_equal M A rho (add t u) (eap_small (N.to_nat (term_denote nu t) + N.to_nat (term_denote nu u)))).
      transitivity (add (eap_small (N.to_nat (term_denote nu t))) (eap_small (N.to_nat (term_denote nu u))));
        [apply ent_addition_proper; assumption|apply eas_small_add; exact HM].
    + cbn [term_denote arithmetic_fn2]. rewrite N2Nat.inj_mul.
      change (ent_equal M A rho (mul t u) (eap_small (N.to_nat (term_denote nu t) * N.to_nat (term_denote nu u)))).
      transitivity (mul (eap_small (N.to_nat (term_denote nu t))) (eap_small (N.to_nat (term_denote nu u))));
        [apply ent_multiplication_proper; assumption|apply eas_small_mul; exact HM].
Qed.

Theorem enfs_term_denote rho nu t v : enfs_values rho nu -> term_wf TEA t = true ->
  (er_term_denote M rho t v <-> eaa_index_value M (N.to_nat (term_denote nu t)) v).
Proof.
  intros H Ht. rewrite <- (eana_small_denote M rho _ v).
  exact (er_equal_term_evaluations M A rho _ _ (enfs_term_small rho nu t H Ht) v).
Qed.

Lemma enfs_index_equal m n a b : eaa_index_value M m a -> eaa_index_value M n b ->
  (er_equality M a b <-> m = n).
Proof.
  intros Ha Hb. pose (rho := fun _ : nat => a).
  rewrite <- (er_eq_values M A rho (eap_small m) (eap_small n) a b
    (proj2 (eana_small_denote M rho m a) Ha) (proj2 (eana_small_denote M rho n b) Hb)).
  exact (eas_small_equal M HM rho m n).
Qed.
Lemma enfs_index_order m n a b : eaa_index_value M m a -> eaa_index_value M n b ->
  (er_order M a b <-> (m <= n)%nat).
Proof.
  intros Ha Hb. pose (rho := fun _ : nat => a).
  rewrite <- (er_le_values M A rho (eap_small m) (eap_small n) a b
    (proj2 (eana_small_denote M rho m a) Ha) (proj2 (eana_small_denote M rho n b) Hb)).
  exact (eas_small_order M classic HM rho m n).
Qed.

Theorem enfs_below_index n b x : eaa_index_value M n b -> er_order M x b ->
  exists k, (k <= n)%nat /\ eaa_index_value M k x.
Proof.
  revert b. induction n; intros b Hb Hxb.
  - exists 0%nat. split; [lia|]. exact (proj2 (er_zero_proper M A x b
      (proj1 (erb_order_zero M Base x b Hb) Hxb)) Hb).
  - destruct Hb as [a [Ha Hab]]. apply (proj1 (erb_order_successor M Base x a b Hab)) in Hxb as [Hxa|E].
    + destruct (IHn a Ha Hxa) as [k [Hk Hx]]. exists k. split; [lia|exact Hx].
    + exists (S n). split; [lia|]. apply (proj1 (eana_small_denote M (fun _ => b) (S n) x)).
      apply (proj2 (er_term_output_proper M A (fun _ => b) (eap_small (S n)) x b E)).
      apply (proj2 (eana_small_denote M (fun _ => b) (S n) b)). now exists a.
Qed.

Lemma enfs_equal rho nu a b : enfs_values rho nu ->
  term_wf TEA a = true -> term_wf TEA b = true ->
  (er_formula_denote M rho (Eq a b) <-> term_denote nu a = term_denote nu b).
Proof.
  intros Hr Ha Hb. destruct (er_term_total M A rho a) as [x Hx],
    (er_term_total M A rho b) as [y Hy].
  rewrite (er_eq_values M A rho a b x y Hx Hy),
    (enfs_index_equal _ _ x y (proj1 (enfs_term_denote rho nu a x Hr Ha) Hx)
      (proj1 (enfs_term_denote rho nu b y Hr Hb) Hy)).
  split; [apply N2Nat.inj|intro H; now rewrite H].
Qed.
Lemma enfs_order rho nu a b : enfs_values rho nu ->
  term_wf TEA a = true -> term_wf TEA b = true ->
  (er_formula_denote M rho (le a b) <-> (term_denote nu a <= term_denote nu b)%N).
Proof.
  intros Hr Ha Hb. destruct (er_term_total M A rho a) as [x Hx],
    (er_term_total M A rho b) as [y Hy].
  rewrite (er_le_values M A rho a b x y Hx Hy),
    (enfs_index_order _ _ x y (proj1 (enfs_term_denote rho nu a x Hr Ha) Hx)
      (proj1 (enfs_term_denote rho nu b y Hr Hb) Hy)).
  lia.
Qed.

Theorem enfs_bounded_denote p : bounded p -> forall rho nu,
  enfs_values rho nu -> formula_wf TEA p = true ->
  (er_formula_denote M rho p <-> formula_denote nu p).
Proof.
  intro Hbounded. induction Hbounded as [a b|r a|r a b|r a b c|p Hp IH|p q Hp IH Hq IQ|t p Hfresh Hp IH];
    intros rho nu Hr Hwf.
  - apply andb_true_iff in Hwf as [Ha Hb]. apply enfs_equal; assumption.
  - discriminate.
  - destruct r; [|discriminate]. apply andb_true_iff in Hwf as [Ha Hb].
    cbn in Ha. change (er_formula_denote M rho (le a b) <-> (term_denote nu a <= term_denote nu b)%N).
    apply enfs_order; assumption.
  - discriminate.
  - change (~er_formula_denote M rho p <-> ~formula_denote nu p). now rewrite (IH rho nu Hr Hwf).
  - apply andb_true_iff in Hwf as [HWp HWq].
    change ((er_formula_denote M rho p -> er_formula_denote M rho q) <->
      (formula_denote nu p -> formula_denote nu q)).
    now rewrite (IH rho nu Hr HWp), (IQ rho nu Hr HWq).
  - apply andb_true_iff in Hwf as [HWt HWp]. cbn in HWt.
    pose (u := ren_term Nat.pred t).
    assert (Et : ren_term S u = t) by (apply enfs_unlift_term; exact Hfresh).
    assert (HWu : term_wf TEA u = true) by (unfold u; now rewrite term_wf_ren).
    destruct (er_term_total M A rho u) as [b Hb].
    pose proof (proj1 (enfs_term_denote rho nu u b Hr HWu) Hb) as Hbi.
    assert (Hbound : forall x, er_term_denote M (er_extend M x rho) t b).
    { intro x. rewrite <- Et. exact (proj2 (enc_term_lift M rho u x b) Hb). }
    assert (Ebound : forall x, term_denote (extend_valuation x nu) t = term_denote nu u).
    { intro x. rewrite <- Et, term_denote_lift. reflexivity. }
    change ((forall x, er_formula_denote M (er_extend M x rho) (le (Var 0) t) ->
      er_formula_denote M (er_extend M x rho) p) <->
      forall x, (term_denote (extend_valuation x nu) (Var 0) <= term_denote (extend_valuation x nu) t)%N ->
        formula_denote (extend_valuation x nu) p).
    split.
    + intros H x Hx. rewrite Ebound in Hx. cbn [term_denote extend_valuation] in Hx.
      destruct (eaa_index_value_total M HM (N.to_nat x)) as [a Ha].
      apply (proj1 (IH (er_extend M a rho) (extend_valuation x nu) (enfs_values_extend rho nu a x Hr Ha) HWp)).
      apply H. apply (proj2 (er_le_values M A (er_extend M a rho) (Var 0) t a b
        (er_var_eval M A (er_extend M a rho) 0) (Hbound a))).
      apply (proj2 (enfs_index_order _ _ a b Ha Hbi)). lia.
    + intros H x Hx. apply (proj1 (er_le_values M A (er_extend M x rho) (Var 0) t x b
        (er_var_eval M A (er_extend M x rho) 0) (Hbound x))) in Hx.
      destruct (enfs_below_index _ b x Hbi Hx) as [k [Hk Hki]].
      assert (Hkx : eaa_index_value M (N.to_nat (N.of_nat k)) x) by (now rewrite Nat2N.id).
      apply (proj2 (IH (er_extend M x rho) (extend_valuation (N.of_nat k) nu)
        (enfs_values_extend rho nu x (N.of_nat k) Hr Hkx) HWp)).
      apply H. rewrite Ebound. cbn [term_denote extend_valuation]. lia.
Qed.

Theorem enfs_delta0_denote rho nu p : enfs_values rho nu -> delta0b TEA p = true ->
  (er_formula_denote M rho p <-> formula_denote nu p).
Proof. intros Hr Hp. apply delta0b_correct in Hp as [Hw Hb]. now apply enfs_bounded_denote. Qed.

Theorem enfs_closed_valid rho p : closed p = true -> delta0b TEA p = true ->
  formula_denote (fun _ => 0%N) p -> er_formula_denote M rho p.
Proof.
  intros Hclosed Hdelta Hstandard. destruct (er_zero_total M A) as [z Hz].
  assert (Hs : subst (fun _ => zero) p = p).
  { transitivity (subst Var p); [|apply subst_id].
    apply (subst_ext_scoped 0); [intros i Hi; lia|exact Hclosed]. }
  rewrite <- Hs. apply (proj2 (er_formula_denote_subst M A rho (fun _ => z)
    (fun _ => zero) p ltac:(intro; exact Hz))).
  exact (proj2 (enfs_delta0_denote (fun _ => z) (fun _ => 0%N) p
    ltac:(intro; exact Hz) Hdelta) Hstandard).
Qed.

End FiniteSemantics.
Print Assumptions enfs_term_denote.
Print Assumptions enfs_below_index.
Print Assumptions enfs_delta0_denote.
Print Assumptions enfs_closed_valid.
