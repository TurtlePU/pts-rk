(** Binary membership in arbitrary original EA models.  Carrier equality
    remains the model's setoid equality; no representatives are chosen. *)
From Stdlib Require Import Lists.List Setoid Morphisms.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EARelationalValueHelpers EANativeInduction EANativeModelLaws EANativeOrder
  EANativeTermAlgebra EANativeTermOrder EANativeAddition EANativeAdditionOrder
  EANativeMultiplication EANativeExponent EANativeCodingAlgebra EANativeCodingSyntax
  EANativeQuotient EANativeFieldSemantics EANativeFields EANativeEvalTactics
  EAAckermannSyntax.
Import ListNotations.
Unset Implicit Arguments.

Definition eaa_one M o := exists z, er_zero M z /\ er_successor M z o.
Definition eaa_member M i a := exists o, eaa_one M o /\ ean_field M a o i o.

Section Bits.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let B := ean_model_base_laws M classic HM.

Lemma eaa_one_total : exists o, eaa_one M o.
Proof.
  destruct (er_zero_total M A) as [z Hz], (er_unary_total M A 0 z) as [o Ho].
  exists o,z. auto.
Qed.

Lemma eaa_one_eval rho o : eaa_one M o -> er_term_denote M rho one o.
Proof. intros [z [Hz Ho]]. exact (er_fn1_eval M rho 0 zero z o Hz Ho). Qed.

Lemma eaa_one_unique o u : eaa_one M o -> eaa_one M u -> er_equality M o u.
Proof.
  intros Ho Hu. exact (er_term_unique M A (enc_values M []) one o u
    (eaa_one_eval _ o Ho) (eaa_one_eval _ u Hu)).
Qed.

Lemma eaa_one_nonzero o : eaa_one M o -> ~ er_zero M o.
Proof.
  intros [z [Hz Ho]] Hoz. exact (erb_successor_nonzero M B z o o Ho Hoz
    (er_eq_refl M A o)).
Qed.

Theorem eaa_member_one i a o : eaa_one M o ->
  (eaa_member M i a <-> ean_field M a o i o).
Proof.
  intro Ho. split.
  - intros [u [Hu H]]. apply (proj1 (ean_field_proper M classic A a a u o i i u o
      (er_eq_refl M A a) (eaa_one_unique u o Hu Ho) (er_eq_refl M A i)
      (eaa_one_unique u o Hu Ho))), H.
  - intro H. exists o. auto.
Qed.

Theorem eaa_member_proper i j a b : er_equality M i j -> er_equality M a b ->
  (eaa_member M i a <-> eaa_member M j b).
Proof.
  intros E F. destruct eaa_one_total as [o Ho]. rewrite !eaa_member_one by exact Ho.
  exact (ean_field_proper M classic A a b o o i j o o F
    (er_eq_refl M A o) E (er_eq_refl M A o)).
Qed.

Theorem eaa_member_denote rho ti ta i a :
  er_term_denote M rho ti i -> er_term_denote M rho ta a ->
  (er_formula_denote M rho (eaa_member_formula ti ta) <-> eaa_member M i a).
Proof.
  intros Hi Ha. destruct eaa_one_total as [o Ho]. rewrite (eaa_member_one i a o Ho).
  unfold eaa_member_formula, bit_formula. apply ean_field_denote;
    assumption || now apply eaa_one_eval.
Qed.

Theorem eaa_member_zero i z : er_zero M z -> ~ eaa_member M i z.
Proof.
  intros Hz [o [Ho H]]. apply (eaa_one_nonzero o Ho).
  pose proof (ean_field_bound M classic HM z o i o H) as Hoz.
  apply (proj1 (er_zero_proper M A z o
    (er_eq_sym M A o z (proj1 (erb_order_zero M B o z Hz) Hoz)))), Hz.
Qed.

Lemma eaa_exp_one rho : ent_equal M A rho (exp2 one) (succ one).
Proof.
  unfold one at 1. setoid_rewrite (ent_exp_successor M HM rho zero).
  setoid_rewrite (ent_exp_zero M HM rho).
  unfold one at 2. setoid_rewrite (ent_add_successor M HM rho one zero).
  setoid_rewrite (ent_add_zero M HM rho one). reflexivity.
Qed.

Lemma eaa_exp_one_value o t : eaa_one M o -> er_successor M o t -> er_exponent M o t.
Proof.
  intros Ho Ht. pose (rho := enc_values M []).
  apply (proj1 (erv_unary M A rho 1 one o t (eaa_one_eval rho o Ho))).
  apply (proj2 (er_equal_term_evaluations M A rho (exp2 one) (succ one)
    (eaa_exp_one rho) t)). exact (er_fn1_eval M rho 0 one o t (eaa_one_eval rho o Ho) Ht).
Qed.

Lemma eaa_binary_digit o r : eaa_one M o -> enc_exp_fits M r o ->
  er_zero M r \/ er_equality M r o.
Proof.
  intros [z [Hz Ho]] Hfit. destruct (er_unary_total M A 0 o) as [t Ht].
  assert (Hone : eaa_one M o) by (exists z; auto).
  assert (Hrt : ~ er_order M t r) by (exact (Hfit t (eaa_exp_one_value o t Hone Ht))).
  destruct (ean_order_total M classic HM r o) as [Hro|Hor].
  - apply (proj1 (erb_order_successor M B r z o Ho)) in Hro as [Hrz|E].
    + left. apply (proj1 (er_zero_proper M A z r
        (er_eq_sym M A r z (proj1 (erb_order_zero M B r z Hz) Hrz)))), Hz.
    + now right.
  - destruct (ean_order_discrete M classic HM o r t Ht Hor) as [E|H];
      [right; now apply er_eq_sym|contradiction].
Qed.

Lemma eaa_one_fits o : eaa_one M o -> enc_exp_fits M o o.
Proof.
  intros Ho e He. destruct (er_unary_total M A 0 o) as [t Ht].
  pose proof (er_unary_unique M A 1 o e t He (eaa_exp_one_value o t Ho Ht)) as E.
  intro H. apply (ean_successor_strict M classic HM o t Ht).
  exact (proj1 (er_order_proper M A e t o o E (er_eq_refl M A o)) H).
Qed.

Theorem eaa_member_shift c q o i si : eaa_one M o -> er_successor M i si ->
  ean_shift M c o q -> (eaa_member M i q <-> eaa_member M si c).
Proof.
  intros Ho Hsi Hq. rewrite !eaa_member_one by exact Ho.
  exact (ean_shift_field_iff M classic HM c o q i si o Hsi Hq).
Qed.

Lemma eaa_classical_cases (P : Prop) : P \/ ~ P.
Proof. apply classic. tauto. Qed.

Theorem eaa_field_zero_iff a o i z : eaa_one M o -> er_zero M z ->
  (ean_field M a o i z <-> ~ eaa_member M i a).
Proof.
  intros Ho Hz. split.
  - intros H F. apply (eaa_one_nonzero o Ho).
    apply (proj1 (er_zero_proper M A z o
      (ean_field_unique M classic HM a o i z o H
        (proj1 (eaa_member_one i a o Ho) F)))), Hz.
  - intro Hnot. destruct (ean_field_total M classic HM a o i) as [r [_ Hr]].
    destruct (eaa_binary_digit o r Ho (ean_field_fits M HM a o i r Hr)) as [Hzr|E].
    + apply (proj1 (ean_field_proper M classic A a a o o i i r z
        (er_eq_refl M A a) (er_eq_refl M A o) (er_eq_refl M A i)
        (er_zero_unique M A r z Hzr Hz))), Hr.
    + exfalso. apply Hnot, (proj2 (eaa_member_one i a o Ho)).
      apply (proj1 (ean_field_proper M classic A a a o o i i r o
        (er_eq_refl M A a) (er_eq_refl M A o) (er_eq_refl M A i) E)), Hr.
Qed.

Theorem eaa_fields_equal a b o i r s : eaa_one M o ->
  ean_field M a o i r -> ean_field M b o i s ->
  (eaa_member M i a <-> eaa_member M i b) -> er_equality M r s.
Proof.
  intros Ho Hr Hs E. destruct (eaa_classical_cases (eaa_member M i a)) as [Ha|Ha].
  - eapply er_eq_trans; [exact A| |apply er_eq_sym; [exact A|]].
    + exact (ean_field_unique M classic HM a o i r o Hr (proj1 (eaa_member_one i a o Ho) Ha)).
    + exact (ean_field_unique M classic HM b o i s o Hs (proj1 (eaa_member_one i b o Ho) (proj1 E Ha))).
  - destruct (er_zero_total M A) as [z Hz].
    eapply er_eq_trans; [exact A| |apply er_eq_sym; [exact A|]].
    + exact (ean_field_unique M classic HM a o i r z Hr (proj2 (eaa_field_zero_iff a o i z Ho Hz) Ha)).
    + apply (ean_field_unique M classic HM b o i s z Hs).
      apply (proj2 (eaa_field_zero_iff b o i z Ho Hz)). tauto.
Qed.

Theorem eaa_prepend_unique d e o r s a b :
  er_equality M d e -> er_equality M r s ->
  ean_prepend M d o r a -> ean_prepend M e o s b -> er_equality M a b.
Proof.
  intros Ed Er [t [p [Ht [Hp Ha]]]] [u [q [Hu [Hq Hb]]]].
  assert (Ep : er_equality M p q).
  { apply (er_binary_unique M A 1 t d p q Hp).
    exact (proj2 (er_binary_proper M A 1 t u d e q q
      (er_unary_unique M A 1 o t u Ht Hu) Ed (er_eq_refl M A q)) Hq). }
  apply (er_binary_unique M A 0 p r a b Ha).
  exact (proj2 (er_binary_proper M A 0 p q r s b b Ep Er (er_eq_refl M A b)) Hb).
Qed.

Theorem eaa_shift_successor_bound c x sx q o : eaa_one M o ->
  er_successor M x sx -> er_order M c sx -> ean_shift M c o q -> er_order M q x.
Proof.
  intros Ho Hsx Hc Hshift.
  pose proof (ean_order_transitive M classic HM q c sx
    (ean_shift_bound M classic HM c o q Hshift) Hc) as Hqsx.
  destruct (proj1 (erb_order_successor M B q x sx Hsx) Hqsx) as [Hqx|E]; [exact Hqx|].
  exfalso. destruct Hshift as [t [Ht [p [sq [np [Hp [_ [_ [Hpc _]]]]]]]]].
  pose (rho := enc_values M [q;sx]).
  assert (Htwice : ent_order M A rho (mul (Var 0) (exp2 one)) (Var 0)).
  { apply (proj2 (er_le_values M A rho _ (Var 0) p q
      (er_fn2_eval M rho 1 (Var 0) (exp2 one) q t p (er_var_eval M A rho 0)
        (er_fn1_eval M rho 1 one o t (eaa_one_eval rho o Ho) Ht) Hp)
      (er_var_eval M A rho 0))).
    apply (proj2 (er_order_proper M A p p q sx (er_eq_refl M A p) E)).
    exact (ean_order_transitive M classic HM p c sx Hpc Hc). }
  setoid_rewrite (eaa_exp_one rho) in Htwice.
  setoid_rewrite (ent_mul_successor M HM rho (Var 0) one) in Htwice.
  setoid_rewrite (ent_mul_one M classic HM rho (Var 0)) in Htwice.
  assert (Hqz : ent_order M A rho (Var 0) zero).
  { apply (proj1 (ent_add_order_left M classic HM rho (Var 0) (Var 0) zero)).
    setoid_rewrite (ent_add_zero M HM rho (Var 0)). exact Htwice. }
  destruct (er_zero_total M A) as [z Hz].
  pose proof (proj1 (er_le_values M A rho (Var 0) zero q z
    (er_var_eval M A rho 0) Hz) Hqz) as Hqzero.
  apply (erb_successor_nonzero M B x sx z Hsx Hz).
  eapply er_eq_trans; [exact A|exact (er_eq_sym M A q sx E)|].
  exact (proj1 (erb_order_zero M B q z Hz) Hqzero).
Qed.

Theorem eaa_member_successor_bound i si a : er_successor M i si ->
  eaa_member M i a -> er_order M si a.
Proof.
  intros Hsi [o [Ho [k [q [Hk [_ [Hshift Hlow]]]]]]].
  pose (rho := enc_values M [i]).
  assert (Eik : er_equality M i k).
  { exact (proj1 (er_equal_term_evaluations M A rho (mul one (Var 0)) (Var 0)
      (ent_one_mul M classic HM rho (Var 0)) k)
      (er_fn2_eval M rho 1 one (Var 0) o i k (eaa_one_eval rho o Ho)
        (er_var_eval M A rho 0) Hk)). }
  assert (Hqnonzero : ~ er_zero M q).
  { intro Hqz. apply (eaa_one_nonzero o Ho).
    pose proof (proj1 (erb_order_zero M B o q Hqz)
      (ean_low_bound M classic HM q o o Hlow)) as Eoq.
    exact (proj2 (er_zero_proper M A o q Eoq) Hqz). }
  destruct Hshift as [t [Ht [p [sq [np [Hp [_ [_ [Hpa _]]]]]]]]].
  assert (Hit : er_exponent M i t).
  { exact (proj2 (er_unary_proper M A 1 i k t t Eik (er_eq_refl M A t)) Ht). }
  apply (ean_order_transitive M classic HM si t a
    (ean_exponent_index_successor M classic HM i si t Hsi Hit)).
  apply (ean_order_transitive M classic HM t p a); [|exact Hpa].
  apply (ean_mul_self_lower M classic HM t q p Hqnonzero).
  exact (enf_mul_comm M classic HM q t p Hp).
Qed.

Theorem eaa_member_index_bound i a : eaa_member M i a -> er_order M i a.
Proof.
  intro H. destruct (er_unary_total M A 0 i) as [si Hsi].
  exact (ean_order_transitive M classic HM i si a
    (ean_successor_le M classic HM i si Hsi) (eaa_member_successor_bound i si a Hsi H)).
Qed.

End Bits.

Print Assumptions eaa_member_proper.
Print Assumptions eaa_member_denote.
Print Assumptions eaa_member_zero.
Print Assumptions eaa_binary_digit.
Print Assumptions eaa_member_shift.
Print Assumptions eaa_field_zero_iff.
Print Assumptions eaa_fields_equal.
Print Assumptions eaa_shift_successor_bound.
Print Assumptions eaa_member_successor_bound.
