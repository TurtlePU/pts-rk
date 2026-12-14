(** Literal relational semantics of the existing binary-field encodings.
    The definitions expose only ordinary arithmetic graph witnesses. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeCodingSyntax EANativeQuotient.
Import ListNotations.
Unset Implicit Arguments.
From Hw Require Import EANativeEvalTactics.

Definition ean_shift M c k q := exists d,
  er_exponent M k d /\ ean_quotient M c d q.
Definition ean_low M c w r := exists d,
  er_exponent M w d /\ ean_remainder M c d r.
Definition ean_field M c w i r := exists k q,
  er_multiplication M w i k /\ er_order M q c /\
  ean_shift M c k q /\ ean_low M q w r.
Definition ean_sequence_bound M c w n := exists k e,
  er_multiplication M w n k /\ er_exponent M k e /\ ~ er_order M e c.
Definition ean_prepend M d w r e := exists b p,
  er_exponent M w b /\ er_multiplication M b d p /\ er_addition M p r e.

Theorem ean_shift_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho tc tk tq c k q :
  er_term_denote M rho tc c -> er_term_denote M rho tk k ->
  er_term_denote M rho tq q ->
  (er_formula_denote M rho (shift_formula tc tk tq) <-> ean_shift M c k q).
Proof.
  intros Hc Hk Hq. unfold shift_formula, ean_shift. split.
  - intro H. destruct (er_unary_total M A 1 k) as [d Hd]. exists d. split; [exact Hd|].
    exact (proj1 (ean_quotient_denote M classic A rho tc (exp2 tk) tq c d q
      Hc ltac:(enc_eval A) Hq) H).
  - intros [d [Hd H]]. exact (proj2 (ean_quotient_denote M classic A rho tc (exp2 tk) tq c d q
      Hc ltac:(enc_eval A) Hq) H).
Qed.

Theorem ean_low_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho tc tw tr c w r :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tr r ->
  (er_formula_denote M rho (low_formula tc tw tr) <-> ean_low M c w r).
Proof.
  intros Hc Hw Hr. unfold low_formula, ean_low. split.
  - intro H. destruct (er_unary_total M A 1 w) as [d Hd]. exists d. split; [exact Hd|].
    exact (proj1 (ean_remainder_denote M classic A rho tc (exp2 tw) tr c d r
      Hc ltac:(enc_eval A) Hr) H).
  - intros [d [Hd H]]. exact (proj2 (ean_remainder_denote M classic A rho tc (exp2 tw) tr c d r
      Hc ltac:(enc_eval A) Hr) H).
Qed.

Theorem ean_field_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho tc tw ti tr c w i r :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho ti i -> er_term_denote M rho tr r ->
  (er_formula_denote M rho (field_formula tc tw ti tr) <-> ean_field M c w i r).
Proof.
  intros Hc Hw Hi Hr. unfold field_formula, ean_field.
  rewrite (enc_bounded_exists_denote M classic A rho tc _ c Hc).
  split.
  - intros [q [Hqc H]]. apply (er_and_denote M classic) in H as [Hs Hl].
    destruct (er_binary_total M A 1 w i) as [k Hk]. exists k,q.
    repeat split; try assumption.
    + apply (proj1 (ean_shift_denote M classic A (er_extend M q rho)
        (ren_term S tc) (mul (ren_term S tw) (ren_term S ti)) (Var 0) c k q
        ltac:(enc_eval A)
        ltac:(enc_eval A)
        ltac:(enc_eval A))), Hs.
    + exact (proj1 (ean_low_denote M classic A (er_extend M q rho)
        (Var 0) (ren_term S tw) (ren_term S tr) q w r
        ltac:(enc_eval A)
        ltac:(enc_eval A)
        ltac:(enc_eval A)) Hl).
  - intros [k [q [Hk [Hqc [Hs Hl]]]]]. exists q. split; [exact Hqc|].
    apply (proj2 (er_and_denote M classic _ _ _)). split.
    + apply (proj2 (ean_shift_denote M classic A (er_extend M q rho)
        (ren_term S tc) (mul (ren_term S tw) (ren_term S ti)) (Var 0) c k q
        ltac:(enc_eval A)
        ltac:(enc_eval A)
        ltac:(enc_eval A))), Hs.
    + exact (proj2 (ean_low_denote M classic A (er_extend M q rho)
        (Var 0) (ren_term S tw) (ren_term S tr) q w r
        ltac:(enc_eval A)
        ltac:(enc_eval A)
        ltac:(enc_eval A)) Hl).
Qed.

Theorem ean_sequence_bound_denote M (A : er_algebra M) rho tc tw tn c w n :
  er_term_denote M rho tc c -> er_term_denote M rho tw w ->
  er_term_denote M rho tn n ->
  (er_formula_denote M rho (sequence_bound_formula tc tw tn) <->
    ean_sequence_bound M c w n).
Proof.
  intros Hc Hw Hn. unfold sequence_bound_formula, ean_sequence_bound.
  change (~ er_formula_denote M rho (le (exp2 (mul tw tn)) tc) <->
    exists k e, er_multiplication M w n k /\ er_exponent M k e /\ ~ er_order M e c).
  split.
  - intro H. destruct (er_binary_total M A 1 w n) as [k Hk],
      (er_unary_total M A 1 k) as [e He]. exists k,e. repeat split; try assumption.
    intro Hec. apply H, (proj2 (er_le_values M A rho (exp2 (mul tw tn)) tc e c
      ltac:(enc_eval A) Hc)), Hec.
  - intros [k [e [Hk [He H]]]] L. apply H, (proj1 (er_le_values M A rho (exp2 (mul tw tn)) tc e c
      ltac:(enc_eval A) Hc)), L.
Qed.

Theorem ean_prepend_denote M (A : er_algebra M) rho td tw tr te d w r e :
  er_term_denote M rho td d -> er_term_denote M rho tw w ->
  er_term_denote M rho tr r -> er_term_denote M rho te e ->
  (er_formula_denote M rho (Eq te (add (mul (exp2 tw) td) tr)) <-> ean_prepend M d w r e).
Proof.
  intros Hd Hw Hr He. rewrite (enc_eq_value M A rho te _ e He).
  rewrite (erv_binary_right M A rho 0 _ tr r e Hr).
  unfold ean_prepend. split.
  - intros [p [Hp H]]. destruct (er_unary_total M A 1 w) as [b Hb]. exists b,p.
    split; [exact Hb|]. split; [|exact H].
    exact (proj1 (erv_binary M A rho 1 (exp2 tw) td b d p
      ltac:(enc_eval A) Hd) Hp).
  - intros [b [p [Hb [Hp H]]]]. exists p. split; [|exact H].
    exact (proj2 (erv_binary M A rho 1 (exp2 tw) td b d p
      ltac:(enc_eval A) Hd) Hp).
Qed.

Theorem ean_shift_proper M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) c c' k k' q q' : er_equality M c c' ->
  er_equality M k k' -> er_equality M q q' ->
  (ean_shift M c k q <-> ean_shift M c' k' q').
Proof.
  intros Ec Ek Eq. rewrite <- (ean_shift_denote M classic A (enc_values M [c;k;q])
    (Var 0) (Var 1) (Var 2) c k q
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (ean_shift_denote M classic A (enc_values M [c';k';q'])
    (Var 0) (Var 1) (Var 2) c' k' q'
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply (er_formula_valuation_proper M A).
  intros [|[|[|n]]]; cbn [enc_values nth]; try assumption; apply er_eq_refl, A.
Qed.

Theorem ean_low_proper M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) c c' w w' r r' : er_equality M c c' ->
  er_equality M w w' -> er_equality M r r' ->
  (ean_low M c w r <-> ean_low M c' w' r').
Proof.
  intros Ec Ew Er. rewrite <- (ean_low_denote M classic A (enc_values M [c;w;r])
    (Var 0) (Var 1) (Var 2) c w r
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (ean_low_denote M classic A (enc_values M [c';w';r'])
    (Var 0) (Var 1) (Var 2) c' w' r'
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply (er_formula_valuation_proper M A).
  intros [|[|[|n]]]; cbn [enc_values nth]; try assumption; apply er_eq_refl, A.
Qed.

Theorem ean_field_proper M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) c c' w w' i i' r r' : er_equality M c c' ->
  er_equality M w w' -> er_equality M i i' -> er_equality M r r' ->
  (ean_field M c w i r <-> ean_field M c' w' i' r').
Proof.
  intros Ec Ew Ei Er. rewrite <- (ean_field_denote M classic A (enc_values M [c;w;i;r])
    (Var 0) (Var 1) (Var 2) (Var 3) c w i r
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (ean_field_denote M classic A (enc_values M [c';w';i';r'])
    (Var 0) (Var 1) (Var 2) (Var 3) c' w' i' r'
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply (er_formula_valuation_proper M A).
  intros [|[|[|[|n]]]]; cbn [enc_values nth]; try assumption; apply er_eq_refl, A.
Qed.

Theorem ean_sequence_bound_proper M (A : er_algebra M) c c' w w' n n' :
  er_equality M c c' -> er_equality M w w' -> er_equality M n n' ->
  (ean_sequence_bound M c w n <-> ean_sequence_bound M c' w' n').
Proof.
  intros Ec Ew En. rewrite <- (ean_sequence_bound_denote M A (enc_values M [c;w;n])
    (Var 0) (Var 1) (Var 2) c w n
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (ean_sequence_bound_denote M A (enc_values M [c';w';n'])
    (Var 0) (Var 1) (Var 2) c' w' n'
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply (er_formula_valuation_proper M A).
  intros [|[|[|n0]]]; cbn [enc_values nth]; try assumption; apply er_eq_refl, A.
Qed.

Print Assumptions ean_field_denote.
Print Assumptions ean_sequence_bound_denote.
Print Assumptions ean_prepend_denote.
Print Assumptions ean_field_proper.
