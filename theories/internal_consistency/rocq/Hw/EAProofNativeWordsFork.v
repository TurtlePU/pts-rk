(** Native decrease and determinacy facts for the literal frozen Fork graph.
    These apply to arbitrary carrier codes; no standard decoding is assumed. *)
From Stdlib Require Import Lists.List Setoid Morphisms Ring.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EANativeModelLaws EANativeOrder EANativeInduction EANativeCodingSyntax
  EANativeCodingAlgebra EANativeEvalTactics EANativeTermAlgebra EANativeTermOrder
  EANativeAddition EANativeAdditionOrder EANativeMultiplication
  EAAckermannBits EAProofSyntaxV1 EAProofNativeWords.
Import ListNotations.
Unset Implicit Arguments.

Section NativeFork.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eaw_append_exposed rho a b n c :
  er_formula_denote M rho (eap_append_formula a b n c) <->
  ~ent_equal M A rho a zero /\
  er_formula_denote M rho (eap_word_length_formula b n) /\
  ent_equal M A rho (add c (exp2 n)) (add (mul a (exp2 n)) b).
Proof. unfold eap_append_formula. rewrite !(er_and_denote M classic). reflexivity. Qed.

Lemma eaw_append_output_unique rho a b n c d :
  er_formula_denote M rho (eap_append_formula a b n c) ->
  er_formula_denote M rho (eap_append_formula a b n d) -> ent_equal M A rho c d.
Proof.
  rewrite !eaw_append_exposed. intros [_ [_ Hc]] [_ [_ Hd]].
  apply (ent_add_cancel_right M classic HM rho c d (exp2 n)).
  transitivity (add (mul a (exp2 n)) b); [exact Hc|now symmetry].
Qed.

Section Polynomial.
Variable rho : er_valuation M.
Add Ring eaw_word_semiring : (ent_semiring_theory M classic HM rho).
Lemma eaw_successor_add_swap a b : ent_equal M A rho
  (add (succ a) b) (add a (succ b)).
Proof. setoid_rewrite (ent_successor_as_add_one M HM rho). unfold A. ring. Qed.
Lemma eaw_add_swap a b : ent_equal M A rho (add a b) (add b a).
Proof. unfold A. ring. Qed.
End Polynomial.

Lemma eaw_fork_equation_decreases rho a b na nb c :
  ent_order M A rho (exp2 nb) b ->
  ent_equal M A rho (add c (exp2 nb))
    (add (mul (add a (mul (succ one) (exp2 na))) (exp2 nb)) b) ->
  ~ent_order M A rho c a /\ ~ent_order M A rho c b.
Proof.
  intros Hb E. pose (prefix := add a (mul (succ one) (exp2 na))).
  assert (Hea : ent_order M A rho one (exp2 na)) by (apply ent_exp_positive; assumption).
  assert (Heb : ent_order M A rho one (exp2 nb)) by (apply ent_exp_positive; assumption).
  assert (Htwo : ent_order M A rho (succ one) prefix).
  { apply (ent_order_transitive M classic HM rho (succ one) (mul (succ one) (exp2 na)) prefix).
    - exact (ent_mul_self_lower M classic HM rho (succ one) (exp2 na) Hea).
    - apply ent_add_lower_right; assumption. }
  assert (Hone : ent_order M A rho one (mul (succ one) (exp2 na))).
  { apply (ent_order_transitive M classic HM rho one (succ one) (mul (succ one) (exp2 na))).
    - apply ent_order_step, ent_order_reflexive; assumption.
    - exact (ent_mul_self_lower M classic HM rho (succ one) (exp2 na) Hea). }
  assert (Ha : ent_order M A rho (succ a) prefix).
  { setoid_rewrite (ent_successor_as_add_one M HM rho a).
    exact (proj2 (ent_add_order_left M classic HM rho a one (mul (succ one) (exp2 na))) Hone). }
  assert (Hamul : ent_order M A rho (succ a) (mul prefix (exp2 nb))).
  { exact (ent_order_transitive M classic HM rho (succ a) prefix (mul prefix (exp2 nb)) Ha
      (ent_mul_self_lower M classic HM rho prefix (exp2 nb) Heb)). }
  split.
  - apply (proj2 (ent_strict_order M classic HM rho a c)).
    apply (proj1 (ent_add_order_right M classic HM rho (succ a) c (exp2 nb))).
    setoid_rewrite E. exact (ent_add_monotone M classic HM rho
      (succ a) (exp2 nb) (mul prefix (exp2 nb)) b Hamul Hb).
  - assert (Hstep : ent_order M A rho (succ (exp2 nb)) (mul (succ one) (exp2 nb))).
    { pose proof (ent_mul_step_lower M classic HM rho one (exp2 nb) Heb) as H.
      setoid_rewrite (ent_one_mul M classic HM rho (exp2 nb)) in H. exact H. }
    assert (Hmul : ent_order M A rho (succ (exp2 nb)) (mul prefix (exp2 nb))).
    { exact (ent_order_transitive M classic HM rho (succ (exp2 nb))
        (mul (succ one) (exp2 nb)) (mul prefix (exp2 nb)) Hstep
        (ent_mul_monotone_right M classic HM rho (succ one) prefix (exp2 nb) Htwo)). }
    apply (proj2 (ent_strict_order M classic HM rho b c)).
    apply (proj1 (ent_add_order_right M classic HM rho (succ b) c (exp2 nb))).
    setoid_rewrite E. setoid_rewrite (eaw_successor_add_swap rho b (exp2 nb)).
    change (ent_order M A rho (add b (succ (exp2 nb))) (add (mul prefix (exp2 nb)) b)).
    setoid_rewrite (eaw_add_swap rho (mul prefix (exp2 nb)) b).
    exact (proj2 (ent_add_order_left M classic HM rho b (succ (exp2 nb)) (mul prefix (exp2 nb))) Hmul).
Qed.

Theorem eaw_fork_decreases rho ta tb tc a b c :
  er_term_denote M rho ta a -> er_term_denote M rho tb b -> er_term_denote M rho tc c ->
  er_formula_denote M rho (eap_fork_formula ta tb tc) ->
  ~er_order M c a /\ ~er_order M c b.
Proof.
  intros Ha Hb Hc. unfold eap_fork_formula.
  rewrite (enc_bounded_exists_denote M classic A rho ta _ a Ha).
  intro H. destruct H as [na [Hna H]].
  rewrite (enc_bounded_exists_denote M classic A (er_extend M na rho) (ren_term S tb) _ b
    ltac:(enc_eval A)) in H.
  destruct H as [nb [Hnb H]]. apply (er_and_denote M classic) in H as [Hla Happ].
  apply eaw_append_exposed in Happ as [_ [Hlb E]].
  unfold eap_word_length_formula in Hlb. apply (er_and_denote M classic) in Hlb as [Hlow Hhigh].
  destruct (eaw_fork_equation_decreases (er_extend M nb (er_extend M na rho))
    (ren_term S (ren_term S ta)) (ren_term S (ren_term S tb)) (Var 1) (Var 0)
    (ren_term S (ren_term S tc)) Hlow E) as [Hca Hcb].
  unfold ent_order in Hca, Hcb.
  rewrite (er_le_values M A (er_extend M nb (er_extend M na rho)) (ren_term S (ren_term S tc)) (ren_term S (ren_term S ta)) c a
    ltac:(enc_eval A) ltac:(enc_eval A)) in Hca.
  rewrite (er_le_values M A (er_extend M nb (er_extend M na rho)) (ren_term S (ren_term S tc)) (ren_term S (ren_term S tb)) c b
    ltac:(enc_eval A) ltac:(enc_eval A)) in Hcb. auto.
Qed.

End NativeFork.
Print Assumptions eaw_append_output_unique.
Print Assumptions eaw_fork_equation_decreases.
Print Assumptions eaw_fork_decreases.
