(** Total binary fields, shift composition, and prepend for the literal EA
    sequence encoding.  These arguments use the bounded Euclidean division
    theorem and equations in arbitrary EA models. *)
From Stdlib Require Import Lists.List Setoid Morphisms.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EARelationalRecurrences EANativeModelLaws EANativeOrder EANativeTermAlgebra
  EANativeTermOrder EANativeAddition EANativeAdditionOrder EANativeMultiplication
  EANativeExponent EANativeCodingAlgebra EANativeCodingSyntax EANativeQuotient
  EANativeFieldSemantics.
Import ListNotations.
Unset Implicit Arguments.

Section Fields.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let B := ean_model_base_laws M classic HM.

Theorem ean_shift_total c k : exists q, er_order M q c /\ ean_shift M c k q.
Proof.
  destruct (er_unary_total M A 1 k) as [d Hd].
  destruct (ean_quotient_total M classic HM c d
    (ean_exponent_nonzero M classic HM k d Hd)) as [q [Hq Q]].
  exists q. split; [exact Hq|]. exists d; auto.
Qed.

Theorem ean_shift_bound c k q : ean_shift M c k q -> er_order M q c.
Proof. intros [d [Hd Q]]. exact (ean_quotient_bound M classic HM c d q
  (ean_exponent_nonzero M classic HM k d Hd) Q). Qed.

Theorem ean_shift_unique c k q r : ean_shift M c k q -> ean_shift M c k r -> er_equality M q r.
Proof.
  intros [d [Hd Q]] [e [He R]]. apply (ean_quotient_unique M classic HM c d q r Q).
  apply (proj2 (ean_quotient_proper M classic A c c d e r r
    (er_eq_refl M A c) (er_unary_unique M A 1 k d e Hd He) (er_eq_refl M A r))), R.
Qed.

Theorem ean_low_total c w : exists r, er_order M r c /\ ean_low M c w r.
Proof.
  destruct (er_unary_total M A 1 w) as [d Hd].
  destruct (ean_remainder_total M classic HM c d
    (ean_exponent_nonzero M classic HM w d Hd)) as [r [Hr R]].
  exists r. split; [exact Hr|]. exists d; auto.
Qed.

Theorem ean_low_bound c w r : ean_low M c w r -> er_order M r c.
Proof. intros [d [_ R]]. exact (ean_remainder_bound M classic HM c d r R). Qed.

Theorem ean_low_fits c w r : ean_low M c w r -> enc_exp_fits M r w.
Proof.
  intros [d [Hd [H _]]] e He Her. apply H.
  exact (proj2 (er_order_proper M A d e r r
    (er_unary_unique M A 1 w d e Hd He) (er_eq_refl M A r)) Her).
Qed.

Theorem ean_low_unique c w r s : ean_low M c w r -> ean_low M c w s -> er_equality M r s.
Proof.
  intros [d [Hd R]] [e [He S]]. apply (ean_remainder_unique M classic HM c d r s R).
  apply (proj2 (ean_remainder_proper M classic A c c d e s s
    (er_eq_refl M A c) (er_unary_unique M A 1 w d e Hd He) (er_eq_refl M A s))), S.
Qed.

Theorem ean_field_total c w i : exists r, er_order M r c /\ ean_field M c w i r.
Proof.
  destruct (er_binary_total M A 1 w i) as [k Hk],
    (ean_shift_total c k) as [q [Hq Q]], (ean_low_total q w) as [r [Hr R]].
  exists r. split; [exact (ean_order_transitive M classic HM r q c Hr Hq)|].
  exists k,q; auto.
Qed.

Theorem ean_field_bound c w i r : ean_field M c w i r -> er_order M r c.
Proof. intros [k [q [_ [Hq [_ R]]]]]. exact (ean_order_transitive M classic HM r q c
  (ean_low_bound q w r R) Hq). Qed.

Theorem ean_field_fits c w i r : ean_field M c w i r -> enc_exp_fits M r w.
Proof. intros [k [q [_ [_ [_ R]]]]]. exact (ean_low_fits q w r R). Qed.

Theorem ean_field_unique c w i r s : ean_field M c w i r -> ean_field M c w i s ->
  er_equality M r s.
Proof.
  intros [k [q [Hk [_ [Q R]]]]] [l [u [Hl [_ [U S]]]]].
  assert (Q' : ean_shift M c k u).
  { apply (proj2 (ean_shift_proper M classic A c c k l u u
      (er_eq_refl M A c) (er_binary_unique M A 1 w i k l Hk Hl)
      (er_eq_refl M A u))), U. }
  apply (ean_low_unique q w r s R).
  apply (proj2 (ean_low_proper M classic A q u w w s s
    (ean_shift_unique c k q u Q Q') (er_eq_refl M A w) (er_eq_refl M A s))), S.
Qed.

Lemma enf_zero_mul z d : er_zero M z -> er_multiplication M z d z.
Proof.
  intro Hz. pose (rho := enc_values M [d]).
  apply (proj1 (erv_binary M A rho 1 zero (Var 0) z d z Hz (er_var_eval M A rho 0))).
  apply (proj2 (er_equal_term_evaluations M A rho (mul zero (Var 0)) zero
    (ent_zero_mul M classic HM rho (Var 0)) z)), Hz.
Qed.

Lemma enf_mul_comm a b c : er_multiplication M a b c -> er_multiplication M b a c.
Proof.
  intro H. pose (rho := enc_values M [a;b]).
  apply (proj1 (erv_binary M A rho 1 (Var 1) (Var 0) b a c
    (er_var_eval M A rho 1) (er_var_eval M A rho 0))).
  apply (proj1 (er_equal_term_evaluations M A rho (mul (Var 0) (Var 1)) (mul (Var 1) (Var 0))
    (ent_mul_commutative M classic HM rho (Var 0) (Var 1)) c)).
  exact (er_fn2_eval M rho 1 _ _ a b c (er_var_eval M A rho 0) (er_var_eval M A rho 1) H).
Qed.

Theorem ean_shift_zero c z : er_zero M z -> ean_shift M c z c.
Proof.
  intro Hz. pose (rho := enc_values M [c]).
  apply (proj1 (ean_shift_denote M classic A rho (Var 0) zero (Var 0) c z c
    (er_var_eval M A rho 0) Hz (er_var_eval M A rho 0))).
  unfold shift_formula. rewrite (enq_formula M classic HM).
  setoid_rewrite (ent_exp_zero M HM rho). setoid_rewrite (ent_mul_one M classic HM rho).
  split; [apply ent_order_reflexive; assumption|apply ent_successor_strict; assumption].
Qed.

Theorem ean_remainder_small c d : ~ er_order M d c -> ean_remainder M c d c.
Proof.
  intro H. split; [exact H|]. destruct (er_zero_total M A) as [z Hz].
  exists z,z. split; [exact (ean_zero_le M classic HM z c Hz)|].
  split; [exact (enf_zero_mul z d Hz)|].
  apply (ean_add_commutative M classic HM c z c), (proj2 (er_add_zero_iff M A B c z c Hz)).
  apply er_eq_refl, A.
Qed.

Theorem ean_low_small c w : enc_exp_fits M c w -> ean_low M c w c.
Proof. intro H. destruct (er_unary_total M A 1 w) as [d Hd]. exists d.
  split; [exact Hd|apply ean_remainder_small, (H d Hd)]. Qed.

Theorem ean_zero_fits z w : er_zero M z -> enc_exp_fits M z w.
Proof.
  intros Hz e He Hle. apply (ean_exponent_nonzero M classic HM w e He).
  apply (proj2 (er_zero_proper M A e z (proj1 (erb_order_zero M B e z Hz) Hle))), Hz.
Qed.

Theorem ean_field_zero c w z r : er_zero M z ->
  (ean_field M c w z r <-> ean_low M c w r).
Proof.
  intro Hz. split.
  - intros [k [q [Hk [_ [Q R]]]]].
    pose proof (proj1 (er_mul_zero_iff M A B w z k Hz) Hk) as Hzk.
    pose proof (ean_shift_unique c k q c Q (ean_shift_zero c k Hzk)) as E.
    apply (proj1 (ean_low_proper M classic A q c w w r r E
      (er_eq_refl M A w) (er_eq_refl M A r))), R.
  - intro R. exists z,c. split.
    + apply (proj2 (er_mul_zero_iff M A B w z z Hz)), Hz.
    + split; [apply ean_order_reflexive; assumption|]. split; [apply ean_shift_zero, Hz|exact R].
Qed.

Theorem ean_field_small c w z : er_zero M z -> enc_exp_fits M c w -> ean_field M c w z c.
Proof. intros Hz H. apply (proj2 (ean_field_zero c w z c Hz)), ean_low_small, H. Qed.

Lemma enf_rotate rho q a b : ent_equal M A rho (mul q (mul a b)) (mul (mul q b) a).
Proof.
  setoid_rewrite (ent_mul_commutative M classic HM rho a b).
  symmetry. apply ent_mul_associative; assumption.
Qed.

Lemma enf_quotient_compose rho c a q b r :
  er_formula_denote M rho (quotient_formula c a q) ->
  er_formula_denote M rho (quotient_formula q b r) ->
  er_formula_denote M rho (quotient_formula c (mul a b) r).
Proof.
  rewrite !(enq_formula M classic HM). intros [Hlo Hhi] [L U]. split.
  - setoid_rewrite (enf_rotate rho r a b).
    exact (ent_order_transitive M classic HM rho (mul (mul r b) a) (mul q a) c
      (ent_mul_monotone_right M classic HM rho (mul r b) q a L) Hlo).
  - setoid_rewrite (enf_rotate rho (succ r) a b). intro H. apply Hhi.
    exact (ent_order_transitive M classic HM rho (mul (succ q) a)
      (mul (mul (succ r) b) a) c
      (ent_mul_monotone_right M classic HM rho (succ q) (mul (succ r) b) a
        (proj1 (ent_strict_order M classic HM rho q (mul (succ r) b)) U)) H).
Qed.

Lemma enf_shift_compose rho c a q b r :
  er_formula_denote M rho (shift_formula c a q) ->
  er_formula_denote M rho (shift_formula q b r) ->
  er_formula_denote M rho (shift_formula c (add a b) r).
Proof.
  unfold shift_formula. intros H Q.
  pose proof (enf_quotient_compose rho c (exp2 a) q (exp2 b) r H Q) as R.
  rewrite (enq_formula M classic HM) in R |- *.
  setoid_rewrite (ent_exp_add M classic HM rho a b). exact R.
Qed.

Theorem ean_shift_add c a q b r ab : er_addition M a b ab ->
  ean_shift M c a q -> ean_shift M q b r -> ean_shift M c ab r.
Proof.
  intros Hab H Q. pose (rho := enc_values M [c;a;q;b;r]).
  apply (proj1 (ean_shift_denote M classic A rho (Var 0) (add (Var 1) (Var 3))
    (Var 4) c ab r (er_var_eval M A rho 0)
    (er_fn2_eval M rho 0 _ _ a b ab (er_var_eval M A rho 1) (er_var_eval M A rho 3) Hab)
    (er_var_eval M A rho 4))).
  apply (enf_shift_compose rho (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)).
  - exact (proj2 (ean_shift_denote M classic A rho _ _ _ c a q
      (er_var_eval M A rho 0) (er_var_eval M A rho 1) (er_var_eval M A rho 2)) H).
  - exact (proj2 (ean_shift_denote M classic A rho _ _ _ q b r
      (er_var_eval M A rho 2) (er_var_eval M A rho 3) (er_var_eval M A rho 4)) Q).
Qed.

Theorem ean_shift_field c w q i si r : er_successor M i si -> ean_shift M c w q ->
  ean_field M q w i r -> ean_field M c w si r.
Proof.
  intros Hsi Q [k [u [Hk [_ [U R]]]]].
  destruct (er_binary_total M A 0 k w) as [sk Hsk]. exists sk,u. split.
  - exact (proj2 (er_mul_successor_iff M A B w i si k sk Hsi Hk) Hsk).
  - split.
    + exact (ean_order_transitive M classic HM u q c (ean_shift_bound q k u U)
        (ean_shift_bound c w q Q)).
    + split; [|exact R]. apply (ean_shift_add c w q k u sk); try assumption.
      exact (ean_add_commutative M classic HM k w sk Hsk).
Qed.

Theorem ean_shift_field_iff c w q i si r : er_successor M i si -> ean_shift M c w q ->
  (ean_field M q w i r <-> ean_field M c w si r).
Proof.
  intros Hsi Q. split; [apply ean_shift_field; assumption|]. intro R.
  destruct (ean_field_total q w i) as [s [_ S]].
  pose proof (ean_field_unique c w si s r (ean_shift_field c w q i si s Hsi Q S) R) as E.
  apply (proj1 (ean_field_proper M classic A q q w w i i s r
    (er_eq_refl M A q) (er_eq_refl M A w) (er_eq_refl M A i) E)), S.
Qed.

Theorem ean_prepend_total d w r : exists e, ean_prepend M d w r e.
Proof.
  destruct (er_unary_total M A 1 w) as [b Hb], (er_binary_total M A 1 b d) as [p Hp],
    (er_binary_total M A 0 p r) as [e He]. exists e,b,p; auto.
Qed.

Theorem ean_prepend_split d w r e : enc_exp_fits M r w -> ean_prepend M d w r e ->
  ean_shift M e w d /\ ean_low M e w r.
Proof.
  intros Hfit [b [p [Hb [Hp Ha]]]].
  pose proof (enf_mul_comm b d p Hp) as Hdp.
  pose proof (ean_decomposition_quotient M classic HM e b d r p Hdp Ha (Hfit b Hb)) as Q.
  split.
  - exists b; auto.
  - exists b. split; [exact Hb|]. split; [exact (Hfit b Hb)|].
    exists d,p. split; [|auto].
    exact (ean_quotient_bound M classic HM e b d (ean_exponent_nonzero M classic HM w b Hb) Q).
Qed.

Theorem ean_prepend_first d w r e z : er_zero M z -> enc_exp_fits M r w ->
  ean_prepend M d w r e -> ean_field M e w z r.
Proof. intros Hz Hfit H. apply (proj2 (ean_field_zero e w z r Hz)).
  exact (proj2 (ean_prepend_split d w r e Hfit H)). Qed.

Theorem ean_prepend_field d w r e i si x : er_successor M i si -> enc_exp_fits M r w ->
  ean_prepend M d w r e -> ean_field M d w i x -> ean_field M e w si x.
Proof. intros Hsi Hfit H F. apply (ean_shift_field e w d i si x Hsi);
  [exact (proj1 (ean_prepend_split d w r e Hfit H))|exact F]. Qed.

Theorem ean_shift_decomposition c w q r : ean_shift M c w q -> ean_low M c w r ->
  ean_prepend M q w r c.
Proof.
  intros [d [Hd Q]] [e [He R]].
  assert (R' : ean_remainder M c d r).
  { apply (proj2 (ean_remainder_proper M classic A c c d e r r
      (er_eq_refl M A c) (er_unary_unique M A 1 w d e Hd He) (er_eq_refl M A r))), R. }
  destruct R' as [Hsmall [u [p [_ [Hp Ha]]]]].
  pose proof (ean_quotient_unique M classic HM c d u q
    (ean_decomposition_quotient M classic HM c d u r p Hp Ha Hsmall) Q) as E.
  exists d,p. split; [exact Hd|]. split; [|exact Ha]. apply enf_mul_comm.
  apply (proj1 (er_binary_proper M A 1 u q d d p p E
    (er_eq_refl M A d) (er_eq_refl M A p))), Hp.
Qed.

Theorem ean_field_decomposition c w q z r : er_zero M z -> ean_shift M c w q ->
  ean_field M c w z r -> ean_prepend M q w r c.
Proof. intros Hz Q R. apply ean_shift_decomposition; [exact Q|].
  exact (proj1 (ean_field_zero c w z r Hz) R). Qed.

Theorem ean_sequence_bound_capacity c w n k e : er_multiplication M w n k ->
  er_exponent M k e -> (ean_sequence_bound M c w n <-> ~ er_order M e c).
Proof.
  intros Hk He. pose (rho := enc_values M [c;w;n]).
  rewrite <- (ean_sequence_bound_denote M A rho (Var 0) (Var 1) (Var 2) c w n
    (er_var_eval M A rho 0) (er_var_eval M A rho 1) (er_var_eval M A rho 2)).
  unfold sequence_bound_formula. change
    (~ er_formula_denote M rho (le (exp2 (mul (Var 1) (Var 2))) (Var 0)) <-> ~ er_order M e c).
  rewrite (er_le_values M A rho _ _ e c
    (er_fn1_eval M rho 1 _ k e
      (er_fn2_eval M rho 1 _ _ w n k (er_var_eval M A rho 1) (er_var_eval M A rho 2) Hk) He)
    (er_var_eval M A rho 0)). reflexivity.
Qed.

Theorem ean_sequence_bound_fits c w n k : er_multiplication M w n k ->
  (ean_sequence_bound M c w n <-> enc_exp_fits M c k).
Proof.
  intro Hk. split.
  - intros H e He. exact (proj1 (ean_sequence_bound_capacity c w n k e Hk He) H).
  - intro H. destruct (er_unary_total M A 1 k) as [e He].
    apply (proj2 (ean_sequence_bound_capacity c w n k e Hk He)), (H e He).
Qed.

Theorem ean_sequence_bound_weak c w n k e : ean_sequence_bound M c w n ->
  er_multiplication M w n k -> er_exponent M k e -> er_order M c e.
Proof.
  intros H Hk He. pose proof (proj1 (ean_sequence_bound_capacity c w n k e Hk He) H) as N.
  destruct (ean_order_total M classic HM c e); tauto.
Qed.

Theorem ean_sequence_bound_downward c d w n : er_order M d c ->
  ean_sequence_bound M c w n -> ean_sequence_bound M d w n.
Proof. intros Hdc [k [e [Hk [He H]]]]. exists k,e. repeat split; try assumption.
  intro Hed. apply H. exact (ean_order_transitive M classic HM e d c Hed Hdc). Qed.

Theorem ean_sequence_bound_single c w z o : er_zero M z -> er_successor M z o ->
  enc_exp_fits M c w -> ean_sequence_bound M c w o.
Proof.
  intros Hz Ho Hfit. pose (rho := enc_values M [c;w]).
  apply (proj1 (ean_sequence_bound_denote M A rho (Var 0) (Var 1) one c w o
    (er_var_eval M A rho 0) (er_var_eval M A rho 1)
    (er_fn1_eval M rho 0 zero z o Hz Ho))).
  change (~ ent_order M A rho (exp2 (mul (Var 1) one)) (Var 0)).
  setoid_rewrite (ent_mul_one M classic HM rho (Var 1)).
  exact (proj2 (enc_exp_fits_denote M A rho (Var 0) (Var 1) c w
    (er_var_eval M A rho 0) (er_var_eval M A rho 1)) Hfit).
Qed.

Theorem ean_prepend_bound d w r e n sn : er_successor M n sn ->
  ean_sequence_bound M d w n -> enc_exp_fits M r w -> ean_prepend M d w r e ->
  ean_sequence_bound M e w sn.
Proof.
  intros Hsn Hbound Hfit Hprepend. pose (rho := enc_values M [d;w;r;e;n]).
  pose proof (proj2 (ean_prepend_denote M A rho (Var 0) (Var 1) (Var 2) (Var 3) d w r e
    (er_var_eval M A rho 0) (er_var_eval M A rho 1)
    (er_var_eval M A rho 2) (er_var_eval M A rho 3)) Hprepend) as E.
  change (ent_equal M A rho (Var 3) (add (mul (exp2 (Var 1)) (Var 0)) (Var 2))) in E.
  pose proof (proj2 (ean_sequence_bound_denote M A rho (Var 0) (Var 1) (Var 4) d w n
    (er_var_eval M A rho 0) (er_var_eval M A rho 1) (er_var_eval M A rho 4)) Hbound) as Hb.
  change (~ ent_order M A rho (exp2 (mul (Var 1) (Var 4))) (Var 0)) in Hb.
  pose proof (proj2 (enc_exp_fits_denote M A rho (Var 2) (Var 1) r w
    (er_var_eval M A rho 2) (er_var_eval M A rho 1)) Hfit) as Hr.
  apply (proj1 (ean_sequence_bound_denote M A rho (Var 3) (Var 1) (succ (Var 4)) e w sn
    (er_var_eval M A rho 3) (er_var_eval M A rho 1)
    (er_fn1_eval M rho 0 (Var 4) n sn (er_var_eval M A rho 4) Hsn))).
  change (~ ent_order M A rho (exp2 (mul (Var 1) (succ (Var 4)))) (Var 3)).
  setoid_rewrite E. setoid_rewrite (ent_mul_successor M HM rho (Var 1) (Var 4)).
  setoid_rewrite (ent_exp_add M classic HM rho (mul (Var 1) (Var 4)) (Var 1)).
  setoid_rewrite (ent_mul_commutative M classic HM rho
    (exp2 (mul (Var 1) (Var 4))) (exp2 (Var 1))).
  setoid_rewrite (ent_add_commutative M classic HM rho
    (mul (exp2 (Var 1)) (Var 0)) (Var 2)).
  exact (ent_prepend_bound M classic HM rho (Var 2) (exp2 (Var 1))
    (Var 0) (exp2 (mul (Var 1) (Var 4))) Hr Hb).
Qed.

Lemma enf_shift_fit rho c k q v : er_formula_denote M rho (shift_formula c k q) ->
  ~ ent_order M A rho (exp2 (add k v)) c -> ~ ent_order M A rho (exp2 v) q.
Proof.
  unfold shift_formula. rewrite (enq_formula M classic HM). intros [L _] N H. apply N.
  setoid_rewrite (ent_exp_add M classic HM rho k v).
  setoid_rewrite (ent_mul_commutative M classic HM rho (exp2 k) (exp2 v)).
  exact (ent_order_transitive M classic HM rho (mul (exp2 v) (exp2 k)) (mul q (exp2 k)) c
    (ent_mul_monotone_right M classic HM rho (exp2 v) q (exp2 k) H) L).
Qed.

Theorem ean_shift_fit c k q v kv : er_addition M k v kv -> ean_shift M c k q ->
  enc_exp_fits M c kv -> enc_exp_fits M q v.
Proof.
  intros Hkv Q Hfit. pose (rho := enc_values M [c;k;q;v]).
  apply (proj1 (enc_exp_fits_denote M A rho (Var 2) (Var 3) q v
    (er_var_eval M A rho 2) (er_var_eval M A rho 3))).
  apply (enf_shift_fit rho (Var 0) (Var 1) (Var 2) (Var 3)).
  - exact (proj2 (ean_shift_denote M classic A rho _ _ _ c k q
      (er_var_eval M A rho 0) (er_var_eval M A rho 1) (er_var_eval M A rho 2)) Q).
  - exact (proj2 (enc_exp_fits_denote M A rho (Var 0) (add (Var 1) (Var 3)) c kv
      (er_var_eval M A rho 0) (er_fn2_eval M rho 0 _ _ k v kv
        (er_var_eval M A rho 1) (er_var_eval M A rho 3) Hkv)) Hfit).
Qed.

Theorem ean_shift_field_add c w k wk q i ki r : er_multiplication M w k wk ->
  er_addition M k i ki -> ean_shift M c wk q ->
  (ean_field M q w i r <-> ean_field M c w ki r).
Proof.
  intros Hwk Hki Q. assert (F : forall r, ean_field M q w i r -> ean_field M c w ki r).
  { intros x [wi [u [Hwi [_ [U R]]]]].
    destruct (er_binary_total M A 0 wk wi) as [wki Hwki]. exists wki,u. split.
    - pose (rho := enc_values M [w;k;i;ki]).
      apply (proj1 (erv_binary M A rho 1 (Var 0) (add (Var 1) (Var 2)) w ki wki
        (er_var_eval M A rho 0)
        (er_fn2_eval M rho 0 _ _ k i ki (er_var_eval M A rho 1) (er_var_eval M A rho 2) Hki))).
      apply (proj2 (er_equal_term_evaluations M A rho
        (mul (Var 0) (add (Var 1) (Var 2)))
        (add (mul (Var 0) (Var 1)) (mul (Var 0) (Var 2)))
        (ent_mul_add_right M classic HM rho (Var 0) (Var 1) (Var 2)) wki)).
      exact (er_fn2_eval M rho 0 _ _ wk wi wki
        (er_fn2_eval M rho 1 _ _ w k wk (er_var_eval M A rho 0) (er_var_eval M A rho 1) Hwk)
        (er_fn2_eval M rho 1 _ _ w i wi (er_var_eval M A rho 0) (er_var_eval M A rho 2) Hwi) Hwki).
    - split; [exact (ean_order_transitive M classic HM u q c
        (ean_shift_bound q wi u U) (ean_shift_bound c wk q Q))|].
      split; [exact (ean_shift_add c wk q wi u wki Hwki Q U)|exact R]. }
  split; [apply F|]. intro R. destruct (ean_field_total q w i) as [s [_ S]].
  apply (proj1 (ean_field_proper M classic A q q w w i i s r
    (er_eq_refl M A q) (er_eq_refl M A w) (er_eq_refl M A i)
    (ean_field_unique c w ki s r (F s S) R))), S.
Qed.

End Fields.

Print Assumptions ean_shift_total.
Print Assumptions ean_field_total.
Print Assumptions ean_field_unique.
Print Assumptions ean_shift_add.
Print Assumptions ean_shift_field_add.
Print Assumptions ean_prepend_split.
Print Assumptions ean_field_decomposition.
Print Assumptions ean_sequence_bound_capacity.
Print Assumptions ean_prepend_bound.
Print Assumptions ean_shift_fit.
