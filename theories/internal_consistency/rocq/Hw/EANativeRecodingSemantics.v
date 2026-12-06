(** Exact denotation of the bounded recoding invariant. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeInduction EANativeOrder EANativeCodingSyntax EANativeRecodingSyntax
  EANativeFieldSemantics.
Import ListNotations.
Unset Implicit Arguments.
From Hw Require Import EANativeEvalTactics.

Definition enc_fits M c w n v := forall i, er_order M i n ->
  forall r, er_order M r c -> ean_field M c w i r -> enc_exp_fits M r v.
Definition enc_same M c w d v n := forall i, er_order M i n ->
  forall r, er_order M r c -> ean_field M c w i r -> ean_field M d v i r.
Definition enc_recoded M c w d v n :=
  (exists sn, er_successor M n sn /\ ean_sequence_bound M d v sn) /\
  enc_same M c w d v n.
Definition enc_recode_property M C w v n := forall c, er_order M c C ->
  enc_fits M c w n v -> exists d, enc_recoded M c w d v n.

Lemma enc_term_lift2 M rho t x y v :
  er_term_denote M (er_extend M y (er_extend M x rho))
    (ren_term S (ren_term S t)) v <-> er_term_denote M rho t v.
Proof. rewrite !enc_term_lift. reflexivity. Qed.

Section Denotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem enc_fits_denote rho tc tw tn tv c w n v :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n -> er_term_denote M rho tv v ->
  (er_formula_denote M rho (enc_fits_formula tc tw tn tv) <-> enc_fits M c w n v).
Proof.
  intros Hc Hw Hn Hv. unfold enc_fits_formula, enc_fits.
  rewrite (enc_bounded_forall_denote M A rho tn _ n Hn).
  assert (E : forall i, er_formula_denote M (er_extend M i rho)
    (bounded_forall (ren_term S tc)
      (Imp (field_formula (ren_term S (ren_term S tc))
        (ren_term S (ren_term S tw)) (Var 1) (Var 0))
        (Not (le (exp2 (ren_term S (ren_term S tv))) (Var 0))))) <->
    forall r, er_order M r c -> ean_field M c w i r -> enc_exp_fits M r v).
  { intro i. rewrite (enc_bounded_forall_denote M A _ _ _ c
      (proj2 (enc_term_lift M rho tc i c) Hc)).
    assert (F : forall r, er_formula_denote M (er_extend M r (er_extend M i rho))
      (field_formula (ren_term S (ren_term S tc))
        (ren_term S (ren_term S tw)) (Var 1) (Var 0)) <-> ean_field M c w i r).
    { intro r. apply ean_field_denote; try assumption; enc_eval A. }
    assert (G : forall r, er_formula_denote M (er_extend M r (er_extend M i rho))
      (Not (le (exp2 (ren_term S (ren_term S tv))) (Var 0))) <-> enc_exp_fits M r v).
    { intro r. apply enc_exp_fits_denote; try assumption; enc_eval A. }
    change ((forall r, er_order M r c ->
      (er_formula_denote M (er_extend M r (er_extend M i rho))
        (field_formula (ren_term S (ren_term S tc))
          (ren_term S (ren_term S tw)) (Var 1) (Var 0)) ->
       er_formula_denote M (er_extend M r (er_extend M i rho))
        (Not (le (exp2 (ren_term S (ren_term S tv))) (Var 0))))) <->
      forall r, er_order M r c -> ean_field M c w i r -> enc_exp_fits M r v).
    setoid_rewrite F. setoid_rewrite G. reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem enc_same_denote rho tc tw td tv tn c w d v n :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho td d -> er_term_denote M rho tv v ->
  er_term_denote M rho tn n ->
  (er_formula_denote M rho (enc_same_formula tc tw td tv tn) <-> enc_same M c w d v n).
Proof.
  intros Hc Hw Hd Hv Hn. unfold enc_same_formula, enc_same.
  rewrite (enc_bounded_forall_denote M A rho tn _ n Hn).
  assert (E : forall i, er_formula_denote M (er_extend M i rho)
    (bounded_forall (ren_term S tc)
      (Imp (field_formula (ren_term S (ren_term S tc))
        (ren_term S (ren_term S tw)) (Var 1) (Var 0))
        (field_formula (ren_term S (ren_term S td))
          (ren_term S (ren_term S tv)) (Var 1) (Var 0)))) <->
    forall r, er_order M r c -> ean_field M c w i r -> ean_field M d v i r).
  { intro i. rewrite (enc_bounded_forall_denote M A _ _ _ c
      (proj2 (enc_term_lift M rho tc i c) Hc)).
    assert (F : forall t u x y r,
      er_term_denote M rho t x -> er_term_denote M rho u y ->
      er_formula_denote M (er_extend M r (er_extend M i rho))
        (field_formula (ren_term S (ren_term S t))
          (ren_term S (ren_term S u)) (Var 1) (Var 0)) <-> ean_field M x y i r).
    { intros t u x y r Ht Hu. apply ean_field_denote; try assumption; enc_eval A. }
    change ((forall r, er_order M r c ->
      (er_formula_denote M (er_extend M r (er_extend M i rho))
        (field_formula (ren_term S (ren_term S tc))
          (ren_term S (ren_term S tw)) (Var 1) (Var 0)) ->
       er_formula_denote M (er_extend M r (er_extend M i rho))
        (field_formula (ren_term S (ren_term S td))
          (ren_term S (ren_term S tv)) (Var 1) (Var 0)))) <->
      forall r, er_order M r c -> ean_field M c w i r -> ean_field M d v i r).
    setoid_rewrite (fun r => F tc tw c w r Hc Hw).
    setoid_rewrite (fun r => F td tv d v r Hd Hv). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem enc_recoded_denote rho tc tw td tv tn c w d v n :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho td d -> er_term_denote M rho tv v ->
  er_term_denote M rho tn n ->
  (er_formula_denote M rho (enc_recoded_formula tc tw td tv tn) <->
    enc_recoded M c w d v n).
Proof.
  intros Hc Hw Hd Hv Hn. destruct (er_unary_total M A 0 n) as [sn Hsn].
  unfold enc_recoded_formula, enc_recoded. rewrite (er_and_denote M classic),
    (ean_sequence_bound_denote M A rho td tv (succ tn) d v sn Hd Hv
      (er_fn1_eval M rho 0 tn n sn Hn Hsn)),
    (enc_same_denote rho tc tw td tv tn c w d v n Hc Hw Hd Hv Hn).
  split.
  - intros [Hb Hs]. split; [exists sn; auto|exact Hs].
  - intros [[sn' [Hsn' Hb]] Hs]. split; [|exact Hs].
    exact (proj1 (ean_sequence_bound_proper M A d d v v sn' sn
      (er_eq_refl M A d) (er_eq_refl M A v)
      (er_unary_unique M A 0 n sn' sn Hsn' Hsn)) Hb).
Qed.

End Denotation.

Lemma enc_recoded_length_bound M (A : er_algebra M) c w d v n sn :
  er_successor M n sn -> enc_recoded M c w d v n -> ean_sequence_bound M d v sn.
Proof.
  intros Hsn [[sn' [Hsn' Hb]] _].
  exact (proj1 (ean_sequence_bound_proper M A d d v v sn' sn
    (er_eq_refl M A d) (er_eq_refl M A v)
    (er_unary_unique M A 0 n sn' sn Hsn' Hsn)) Hb).
Qed.

Lemma enc_sequence_capacity M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) d v sn k e :
  er_multiplication M v sn k -> er_exponent M k e ->
  ean_sequence_bound M d v sn -> er_order M d e.
Proof.
  pose (A := er_model_algebra M HM).
  intros Hk He [k' [e' [Hk' [He' Hnot]]]].
  pose proof (er_binary_unique M A 1 v sn k' k Hk' Hk) as Ek.
  assert (Ee : er_equality M e' e).
  { eapply (er_unary_unique M A 1 k); [|exact He].
    apply (proj1 (er_unary_proper M A 1 k' k e' e' Ek (er_eq_refl M A e'))), He'. }
  destruct (ean_order_total M classic HM d e) as [H|H]; [exact H|].
  exfalso. apply Hnot.
  exact (proj2 (er_order_proper M A e' e d d Ee (er_eq_refl M A d)) H).
Qed.

Theorem enc_recode_predicate_denote M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) C w v n :
  er_formula_denote M (er_extend M n (enc_values M [C;w;v])) enc_recode_predicate <->
  enc_recode_property M C w v n.
Proof.
  pose (A := er_model_algebra M HM).
  pose (rho := er_extend M n (enc_values M [C;w;v])).
  destruct (er_unary_total M A 0 n) as [sn Hsn],
    (er_binary_total M A 1 v sn) as [k Hk],
    (er_unary_total M A 1 k) as [e He].
  assert (HC : er_term_denote M rho (Var 1) C) by (apply er_var_eval, A).
  assert (Hcap : forall c, er_term_denote M (er_extend M c rho)
    (exp2 (mul (Var 4) (succ (Var 1)))) e).
  { intro c. enc_eval A. }
  change (er_formula_denote M rho
    (bounded_forall (Var 1)
      (Imp (enc_fits_formula (Var 0) (Var 3) (Var 1) (Var 4))
        (bounded_exists (exp2 (mul (Var 4) (succ (Var 1))))
          (enc_recoded_formula (Var 1) (Var 4) (Var 0) (Var 5) (Var 2))))) <->
    enc_recode_property M C w v n).
  rewrite (enc_bounded_forall_denote M A rho (Var 1) _ C HC).
  assert (F : forall c, er_formula_denote M (er_extend M c rho)
    (enc_fits_formula (Var 0) (Var 3) (Var 1) (Var 4)) <-> enc_fits M c w n v).
  { intro c. apply enc_fits_denote; try assumption; apply er_var_eval, A. }
  assert (G : forall c, er_formula_denote M (er_extend M c rho)
    (bounded_exists (exp2 (mul (Var 4) (succ (Var 1))))
      (enc_recoded_formula (Var 1) (Var 4) (Var 0) (Var 5) (Var 2))) <->
    exists d, er_order M d e /\ enc_recoded M c w d v n).
  { intro c. rewrite (enc_bounded_exists_denote M classic A _ _ _ e (Hcap c)).
    assert (D : forall d, er_formula_denote M (er_extend M d (er_extend M c rho))
      (enc_recoded_formula (Var 1) (Var 4) (Var 0) (Var 5) (Var 2)) <->
      enc_recoded M c w d v n).
    { intro d. apply enc_recoded_denote; try assumption; apply er_var_eval, A. }
    setoid_rewrite D. reflexivity. }
  change ((forall c, er_order M c C ->
    (er_formula_denote M (er_extend M c rho)
      (enc_fits_formula (Var 0) (Var 3) (Var 1) (Var 4)) ->
     er_formula_denote M (er_extend M c rho)
      (bounded_exists (exp2 (mul (Var 4) (succ (Var 1))))
        (enc_recoded_formula (Var 1) (Var 4) (Var 0) (Var 5) (Var 2))))) <->
    enc_recode_property M C w v n).
  setoid_rewrite F. setoid_rewrite G. unfold enc_recode_property. split.
  - intros H c Hc Hfit. destruct (H c Hc Hfit) as [d [_ Hd]]. now exists d.
  - intros H c Hc Hfit. destruct (H c Hc Hfit) as [d Hd]. exists d; split; [|exact Hd].
    apply (enc_sequence_capacity M classic HM d v sn k e Hk He).
    exact (enc_recoded_length_bound M A c w d v n sn Hsn Hd).
Qed.

Theorem enc_recode_bounded_definable M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) C w v :
  ean_bounded_definable M (enc_recode_property M C w v).
Proof.
  exists enc_recode_predicate, (enc_values M [C;w;v]). split.
  - exact enc_recode_predicate_delta0.
  - intro n. apply enc_recode_predicate_denote; assumption.
Qed.

Print Assumptions enc_fits_denote.
Print Assumptions enc_same_denote.
Print Assumptions enc_recoded_denote.
Print Assumptions enc_recode_bounded_definable.
