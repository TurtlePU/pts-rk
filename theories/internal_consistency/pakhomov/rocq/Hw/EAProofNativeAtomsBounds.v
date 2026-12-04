(** Native resource bounds for Atom codes.  Positive payload traces are
    handled by the original Delta0 induction scheme, including at
    nonstandard model indices. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Lia Setoid Morphisms.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EANativeTermAlgebra EANativeTermOrder EANativeAddition EANativeAdditionOrder
  EANativeMultiplication EANativeCodingAlgebra EANativeOrder EANativeInduction EANativeRelationTrace
  EAAckermannNumerals EAProofSyntaxV1 EAProofSyntaxAtoms EAProofSyntaxPatterns
  EAProofNativeWords EAProofNativeWordsFork EAProofNativeWordsBounds
  EAProofNativeSyntaxValues EAProofNativeAtomsSmall EAProofNativeAtomsValues EAProofNativeAtomsInduction.
Import ListNotations.
Unset Implicit Arguments.

Section AtomBounds.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eana_append_right_term rho a b n c :
  er_formula_denote M rho (eap_append_formula a b n c) -> ent_order M A rho b c.
Proof.
  intro H. apply (eaw_append_exposed M classic HM) in H as [Ha [_ E]].
  apply (proj1 (ent_add_order_right M classic HM rho b c (exp2 n))).
  setoid_rewrite E. setoid_rewrite (ent_add_commutative M classic HM rho b (exp2 n)).
  apply (proj2 (ent_add_order_right M classic HM rho (exp2 n) (mul a (exp2 n)) b)).
  setoid_rewrite (ent_mul_commutative M classic HM rho a (exp2 n)).
  exact (ent_mul_self_lower M classic HM rho (exp2 n) a
    (proj1 (ent_nonzero_positive M classic HM rho a) Ha)).
Qed.

Lemma eana_concat_right_bound a b c : eas_concat_values M a b c -> er_order M b c.
Proof.
  intros [n H]. pose (rho := enc_values M [a;b;n;c]).
  apply (proj1 (er_le_values M A rho (Var 1) (Var 3) b c ltac:(enc_eval A) ltac:(enc_eval A))),
    (eana_append_right_term rho (Var 0) (Var 1) (Var 2) (Var 3)).
  apply (proj2 (eas_append_values_denote M classic HM rho (Var 0) (Var 1) (Var 2) (Var 3)
    a b n c ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), H.
Qed.

Lemma eana_append_twice_term rho a b n c :
  ent_order M A rho (add one (succ one)) a ->
  er_formula_denote M rho (eap_append_formula a b n c) -> ~ent_order M A rho c (add b b).
Proof.
  intros Hthree H. apply (eaw_append_exposed M classic HM) in H as [_ [Hlen E]].
  unfold eap_word_length_formula in Hlen. apply (er_and_denote M classic) in Hlen as [_ Hub].
  change (~ent_order M A rho (exp2 (succ n)) b) in Hub.
  setoid_rewrite (ent_exp_successor M HM rho n) in Hub.
  intro Hc. apply Hub.
  apply (proj1 (ent_add_order_right M classic HM rho (add (exp2 n) (exp2 n)) b (exp2 n))).
  assert (Hupper : ent_order M A rho (mul a (exp2 n)) (add b (exp2 n))).
  { apply (proj1 (ent_add_order_right M classic HM rho (mul a (exp2 n)) (add b (exp2 n)) b)).
    pose proof (proj2 (ent_add_order_right M classic HM rho c (add b b) (exp2 n)) Hc) as Hsum.
    setoid_rewrite E in Hsum. setoid_rewrite (eaw_three_split M classic HM rho b (exp2 n)) in Hsum. exact Hsum. }
  pose proof (ent_order_transitive M classic HM rho (mul (add one (succ one)) (exp2 n))
    (mul a (exp2 n)) (add b (exp2 n))
    (ent_mul_monotone_right M classic HM rho (add one (succ one)) a (exp2 n) Hthree) Hupper) as H.
  setoid_rewrite (eaw_three_product M classic HM rho (exp2 n)) in H. exact H.
Qed.

Lemma eana_prefix_twice bits b c bb : (3 <= N.to_nat (word_code bits))%nat ->
  eana_prefix M bits b c -> er_addition M b b bb -> ~er_order M c bb.
Proof.
  intros Hbits [a [Ha [n Happ]]] Hbb. pose (rho := enc_values M [a;b;c;bb;n]).
  assert (E : ent_equal M A rho (Var 0) (eap_small (N.to_nat (word_code bits)))).
  { apply (er_eq_same_value M A rho _ _ a); [enc_eval A|].
    exact (proj2 (eana_small_denote M rho _ a) Ha). }
  apply (proj1 (not_iff_compat (er_le_values M A rho (Var 2) (add (Var 1) (Var 1)) c bb
    ltac:(enc_eval A) ltac:(enc_eval A)))).
  apply (eana_append_twice_term rho (Var 0) (Var 1) (Var 4) (Var 2)).
  - setoid_rewrite E. change (ent_order M A rho (add (eap_small 1) (eap_small 2)) (eap_small (N.to_nat (word_code bits)))).
    setoid_rewrite (eas_small_add M HM rho 1 2). apply (proj2 (eas_small_order M classic HM rho 3 _)), Hbits.
  - apply (proj2 (eas_append_values_denote M classic HM rho (Var 0) (Var 1) (Var 4) (Var 2)
      a b n c ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), Happ.
Qed.

Lemma eana_step_bound n c m d : eana_step M n c m d -> er_order M m d -> er_order M n c.
Proof.
  intros [o [Ho [Hom HS]]] Hmd. destruct (er_binary_total M A 0 d d) as [dd Hdd].
  pose (rho := enc_values M [n;c;m;d;dd]).
  assert (Hmd' : ent_order M A rho (Var 2) (Var 3)).
  { exact (proj2 (er_le_values M A rho (Var 2) (Var 3) m d ltac:(enc_eval A) ltac:(enc_eval A)) Hmd). }
  assert (Hsum : ent_order M A rho (add (Var 2) (Var 2)) (add (Var 3) (Var 3))).
  { exact (ent_add_monotone M classic HM rho (Var 2) (Var 2) (Var 3) (Var 3) Hmd' Hmd'). }
  apply (proj1 (er_le_values M A rho (Var 0) (Var 1) n c ltac:(enc_eval A) ltac:(enc_eval A))).
  change (ent_order M A rho (Var 0) (Var 1)).
  destruct HS as [[Hn Hp]|[q [Hq [Hqn Hp]]]].
  - assert (E : ent_equal M A rho (Var 0) (add (Var 2) (Var 2))) by
      (apply (er_eq_same_value M A rho _ _ n); enc_eval A).
    setoid_rewrite E. apply (ent_order_transitive M classic HM rho
      (add (Var 2) (Var 2)) (succ (add (Var 3) (Var 3))) (Var 1)).
    + exact (ent_order_step M classic HM rho _ _ Hsum).
    + apply (proj1 (ent_strict_order M classic HM rho (add (Var 3) (Var 3)) (Var 1))).
      apply (proj2 (not_iff_compat (er_le_values M A rho (Var 1) (add (Var 3) (Var 3)) c dd
        ltac:(enc_eval A) ltac:(enc_eval A)))).
      exact (eana_prefix_twice [true;false] d c dd ltac:(cbn; lia) Hp Hdd).
  - assert (E : ent_equal M A rho (Var 0) (succ (add (Var 2) (Var 2)))) by
      (apply (er_eq_same_value M A rho _ _ n); enc_eval A).
    setoid_rewrite E. apply (ent_order_transitive M classic HM rho
      (succ (add (Var 2) (Var 2))) (succ (add (Var 3) (Var 3))) (Var 1)).
    + exact (proj2 (ent_successor_order M classic HM rho _ _) Hsum).
    + apply (proj1 (ent_strict_order M classic HM rho (add (Var 3) (Var 3)) (Var 1))).
      apply (proj2 (not_iff_compat (er_le_values M A rho (Var 1) (add (Var 3) (Var 3)) c dd
        ltac:(enc_eval A) ltac:(enc_eval A)))).
      exact (eana_prefix_twice [true;true] d c dd ltac:(cbn; lia) Hp Hdd).
Qed.

Theorem eana_positive_bound n c : eana_positive M n c -> er_order M n c.
Proof.
  intro H. pose (rho := fun _ : nat => er_default M).
  apply (proj1 (ean_le_variables M A (er_extend M c (er_extend M n rho)) 1 0)).
  refine (eana_positive_induction M classic HM (le (Var 1) (Var 0)) rho eq_refl _ _ n c H).
  - intros o t Ho Ht. unfold enrt_relation. apply (proj2 (er_le_values M A (er_extend M t (er_extend M o rho)) (Var 1) (Var 0) o t
      ltac:(enc_eval A) ltac:(enc_eval A))).
    apply (proj1 (er_le_values M A rho (eap_small 1) (eap_small 2) o t
      (proj2 (eana_small_denote M rho 1 o) Ho) (proj2 (eana_small_denote M rho 2 t) Ht))).
    apply (proj2 (eas_small_order M classic HM rho 1 2)). lia.
  - intros nn cc mm dd HS HR. unfold enrt_relation in *. rewrite (ean_le_variables M A) in *.
    exact (eana_step_bound nn cc mm dd HS HR).
Qed.

Theorem eana_atom_twice n c nn : eana_atom M n c -> er_addition M n n nn -> ~er_order M c nn.
Proof.
  intros [[Hz Hfour]|[d [Hdc [Hpositive Hp]]]] Hnn.
  - pose (rho := enc_values M [n;c;nn]).
    assert (En : ent_equal M A rho (Var 0) zero) by
      (apply (er_eq_same_value M A rho _ _ n); [enc_eval A|exact Hz]).
    assert (Ec : ent_equal M A rho (Var 1) (eap_small 4)) by
      (apply (er_eq_same_value M A rho _ _ c); [enc_eval A|exact (proj2 (eana_small_denote M rho 4 c) Hfour)]).
    apply (proj1 (not_iff_compat (er_le_values M A rho (Var 1) (add (Var 0) (Var 0)) c nn
      ltac:(enc_eval A) ltac:(enc_eval A)))).
    change (~ent_order M A rho (Var 1) (add (Var 0) (Var 0))).
    setoid_rewrite En. setoid_rewrite Ec. setoid_rewrite (ent_add_zero M HM rho zero).
    intro H. apply (proj1 (eas_small_order M classic HM rho 4 0)) in H. lia.
  - destruct (er_binary_total M A 0 d d) as [dd Hdd].
    intro Hc. apply (eana_prefix_twice [false;true] d c dd ltac:(cbn; lia) Hp Hdd).
    apply (ean_order_transitive M classic HM c nn dd Hc).
    pose (rho := enc_values M [n;d;nn;dd]).
    apply (proj1 (er_le_values M A rho (add (Var 0) (Var 0)) (add (Var 1) (Var 1)) nn dd
      ltac:(enc_eval A) ltac:(enc_eval A))), (ent_add_monotone M classic HM rho (Var 0) (Var 0) (Var 1) (Var 1));
      apply (proj2 (er_le_values M A rho (Var 0) (Var 1) n d ltac:(enc_eval A) ltac:(enc_eval A))),
        (eana_positive_bound n d Hpositive).
Qed.

End AtomBounds.
Print Assumptions eana_concat_right_bound.
Print Assumptions eana_prefix_twice.
Print Assumptions eana_positive_bound.
Print Assumptions eana_atom_twice.
