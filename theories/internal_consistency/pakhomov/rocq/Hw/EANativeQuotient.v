(** Positive-divisor Euclidean division in arbitrary original EA models.
    Arithmetic values are related by the original graphs; no operation
    representatives are chosen.  The only induction below has a displayed
    bounded formula accepted by the original [delta0b TEA] test. *)
From Stdlib Require Import Lists.List Setoid Morphisms.
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EARelationalValueHelpers EARelationalRecurrences
  EANativeInduction EANativeModelLaws EANativeOrder EANativeTermAlgebra
  EANativeTermOrder EANativeAddition EANativeAdditionOrder EANativeMultiplication
  EANativeExponent EANativeDivision EANativeCodingAlgebra EANativeCodingSyntax.
Import ListNotations.
Unset Implicit Arguments.

Definition ean_quotient M c d q := exists p sq np,
  er_multiplication M q d p /\ er_successor M q sq /\
  er_multiplication M sq d np /\ er_order M p c /\ ~ er_order M np c.

Definition ean_remainder M c d r := ~ er_order M d r /\
  exists q p, er_order M q c /\ er_multiplication M q d p /\ er_addition M p r c.

Theorem ean_quotient_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho tc td tq c d q :
  er_term_denote M rho tc c -> er_term_denote M rho td d ->
  er_term_denote M rho tq q ->
  (er_formula_denote M rho (quotient_formula tc td tq) <-> ean_quotient M c d q).
Proof.
  intros Hc Hd Hq. unfold quotient_formula. rewrite (er_and_denote M classic).
  split.
  - intros [Hl Hu]. destruct (er_binary_total M A 1 q d) as [p Hp],
      (er_unary_total M A 0 q) as [sq Hsq],
      (er_binary_total M A 1 sq d) as [np Hnp].
    exists p,sq,np. repeat split; try assumption.
    + exact (proj1 (er_le_values M A rho (mul tq td) tc p c
        (er_fn2_eval M rho 1 tq td q d p Hq Hd Hp) Hc) Hl).
    + intro H. apply Hu, (proj2 (er_le_values M A rho (mul (succ tq) td) tc np c
        (er_fn2_eval M rho 1 (succ tq) td sq d np
          (er_fn1_eval M rho 0 tq q sq Hq Hsq) Hd Hnp) Hc)), H.
  - intros [p [sq [np [Hp [Hsq [Hnp [Hl Hu]]]]]]]. split.
    + exact (proj2 (er_le_values M A rho (mul tq td) tc p c
        (er_fn2_eval M rho 1 tq td q d p Hq Hd Hp) Hc) Hl).
    + intro H. apply Hu, (proj1 (er_le_values M A rho (mul (succ tq) td) tc np c
        (er_fn2_eval M rho 1 (succ tq) td sq d np
          (er_fn1_eval M rho 0 tq q sq Hq Hsq) Hd Hnp) Hc)), H.
Qed.

Theorem ean_remainder_denote M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) rho tc td tr c d r :
  er_term_denote M rho tc c -> er_term_denote M rho td d ->
  er_term_denote M rho tr r ->
  (er_formula_denote M rho (remainder_formula tc td tr) <-> ean_remainder M c d r).
Proof.
  intros Hc Hd Hr. unfold remainder_formula, ean_remainder.
  rewrite (er_and_denote M classic).
  change ((~ er_formula_denote M rho (le td tr) /\
    er_formula_denote M rho (bounded_exists tc
      (Eq (ren_term S tc) (add (mul (Var 0) (ren_term S td)) (ren_term S tr))))) <->
    ~ er_order M d r /\ exists q p,
      er_order M q c /\ er_multiplication M q d p /\ er_addition M p r c).
  rewrite (er_le_values M A rho td tr d r Hd Hr),
    (enc_bounded_exists_denote M classic A rho tc _ c Hc).
  assert (E : forall q, er_formula_denote M (er_extend M q rho)
    (Eq (ren_term S tc) (add (mul (Var 0) (ren_term S td)) (ren_term S tr))) <->
    exists p, er_multiplication M q d p /\ er_addition M p r c).
  { intro q. rewrite (enc_eq_value M A _ _ _ c
      (proj2 (enc_term_lift M rho tc q c) Hc)).
    rewrite (erv_binary_right M A _ 0 _ _ r c
      (proj2 (enc_term_lift M rho tr q r) Hr)).
    setoid_rewrite (fun p => erv_binary M A (er_extend M q rho) 1 (Var 0)
      (ren_term S td) q d p (er_var_eval M A (er_extend M q rho) 0)
      (proj2 (enc_term_lift M rho td q d) Hd)). reflexivity. }
  setoid_rewrite E. split.
  - intros [H [q [Hq [p [Hp Ha]]]]]. split; [exact H|]. exists q,p; auto.
  - intros [H [q [p [Hq [Hp Ha]]]]]. split; [exact H|]. exists q; split; [exact Hq|].
    exists p; auto.
Qed.

Theorem ean_quotient_proper M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) c c' d d' q q' : er_equality M c c' ->
  er_equality M d d' -> er_equality M q q' ->
  (ean_quotient M c d q <-> ean_quotient M c' d' q').
Proof.
  intros Ec Ed Eq. rewrite <- (ean_quotient_denote M classic A (enc_values M [c;d;q])
    (Var 0) (Var 1) (Var 2) c d q
    (er_var_eval M A _ 0) (er_var_eval M A _ 1) (er_var_eval M A _ 2)),
    <- (ean_quotient_denote M classic A (enc_values M [c';d';q'])
    (Var 0) (Var 1) (Var 2) c' d' q'
    (er_var_eval M A _ 0) (er_var_eval M A _ 1) (er_var_eval M A _ 2)).
  apply (er_formula_valuation_proper M A).
  intros [|[|[|n]]]; cbn [enc_values nth]; try assumption; apply er_eq_refl, A.
Qed.

Theorem ean_remainder_proper M (classic : forall P : Prop, ~~P -> P)
    (A : er_algebra M) c c' d d' r r' : er_equality M c c' ->
  er_equality M d d' -> er_equality M r r' ->
  (ean_remainder M c d r <-> ean_remainder M c' d' r').
Proof.
  intros Ec Ed Er. rewrite <- (ean_remainder_denote M classic A (enc_values M [c;d;r])
    (Var 0) (Var 1) (Var 2) c d r
    (er_var_eval M A _ 0) (er_var_eval M A _ 1) (er_var_eval M A _ 2)),
    <- (ean_remainder_denote M classic A (enc_values M [c';d';r'])
    (Var 0) (Var 1) (Var 2) c' d' r'
    (er_var_eval M A _ 0) (er_var_eval M A _ 1) (er_var_eval M A _ 2)).
  apply (er_formula_valuation_proper M A).
  intros [|[|[|n]]]; cbn [enc_values nth]; try assumption; apply er_eq_refl, A.
Qed.

Section Quotient.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma enq_formula rho c d q : er_formula_denote M rho (quotient_formula c d q) <->
  ent_order M A rho (mul q d) c /\ ~ ent_order M A rho (mul (succ q) d) c.
Proof. unfold quotient_formula. apply er_and_denote, classic. Qed.

Lemma enq_nonzero_term rho t d : er_term_denote M rho t d ->
  (~ er_zero M d <-> ent_order M A rho one t).
Proof.
  intro Hd. rewrite <- (ent_nonzero_positive M classic HM rho t).
  unfold ent_equal. rewrite (enc_eq_value M A rho t zero d Hd). reflexivity.
Qed.

Lemma enq_term_bound rho c d q : ent_order M A rho one d ->
  er_formula_denote M rho (quotient_formula c d q) -> ent_order M A rho q c.
Proof.
  intros Hd H. apply (enq_formula rho c d q) in H as [H _].
  exact (ent_order_transitive M classic HM rho q (mul q d) c
    (ent_mul_self_lower M classic HM rho q d Hd) H).
Qed.

Lemma enq_term_unique rho c d q r :
  er_formula_denote M rho (quotient_formula c d q) ->
  er_formula_denote M rho (quotient_formula c d r) -> ent_equal M A rho q r.
Proof.
  rewrite !enq_formula. intros [Hq Nq] [Hr Nr]. apply ent_order_antisymmetric; try assumption.
  - apply classic. intro H. apply Nr.
    exact (ent_order_transitive M classic HM rho (mul (succ r) d) (mul q d) c
      (ent_mul_monotone_right M classic HM rho (succ r) q d
        (proj1 (ent_strict_order M classic HM rho r q) H)) Hq).
  - apply classic. intro H. apply Nq.
    exact (ent_order_transitive M classic HM rho (mul (succ q) d) (mul r d) c
      (ent_mul_monotone_right M classic HM rho (succ q) r d
        (proj1 (ent_strict_order M classic HM rho q r) H)) Hr).
Qed.

Lemma enq_term_zero rho d : ent_order M A rho one d ->
  er_formula_denote M rho (quotient_formula zero d zero).
Proof.
  intro Hd. apply enq_formula. split.
  - setoid_rewrite (ent_zero_mul M classic HM rho d). apply ent_order_reflexive; assumption.
  - change (~ ent_order M A rho (mul one d) zero).
    setoid_rewrite (ent_one_mul M classic HM rho d).
    intro H. apply (ent_successor_strict M classic HM rho zero).
    exact (ent_order_transitive M classic HM rho one d zero Hd H).
Qed.

Lemma enq_term_next rho c d q : ent_order M A rho one d ->
  er_formula_denote M rho (quotient_formula c d q) ->
  er_formula_denote M rho (quotient_formula (succ c) d q) \/
  er_formula_denote M rho (quotient_formula (succ c) d (succ q)).
Proof.
  intros Hd H. apply enq_formula in H as [Hl Hu].
  destruct (classic (ent_order M A rho (mul (succ q) d) (succ c) \/
    ~ ent_order M A rho (mul (succ q) d) (succ c))) as [Hnext|Hnext]; [tauto| |].
  - right. apply enq_formula. split; [exact Hnext|].
    assert (E : ent_equal M A rho (mul (succ q) d) (succ c)).
    { apply (proj1 (ent_order_successor M classic HM rho (mul (succ q) d) c)) in Hnext.
      destruct Hnext as [H|E]; [contradiction|exact E]. }
    intro H. apply (ent_mul_step_strict M classic HM rho (succ q) d Hd).
    setoid_rewrite E. exact H.
  - left. apply enq_formula. split; [|exact Hnext].
    exact (ent_order_step M classic HM rho (mul q d) c Hl).
Qed.

Theorem ean_quotient_bound c d q : ~ er_zero M d -> ean_quotient M c d q -> er_order M q c.
Proof.
  intros Hd Hq. pose (rho := enc_values M [c;d;q]).
  apply (proj1 (er_le_values M A rho (Var 2) (Var 0) q c
    (er_var_eval M A rho 2) (er_var_eval M A rho 0))).
  apply (enq_term_bound rho (Var 0) (Var 1) (Var 2)).
  - apply (proj1 (enq_nonzero_term rho (Var 1) d (er_var_eval M A rho 1))), Hd.
  - exact (proj2 (ean_quotient_denote M classic A rho _ _ _ c d q
      (er_var_eval M A rho 0) (er_var_eval M A rho 1) (er_var_eval M A rho 2)) Hq).
Qed.

Theorem ean_quotient_unique c d q r :
  ean_quotient M c d q -> ean_quotient M c d r -> er_equality M q r.
Proof.
  intros Hq Hr. pose (rho := enc_values M [c;d;q;r]).
  apply (proj1 (er_eq_values M A rho (Var 2) (Var 3) q r
    (er_var_eval M A rho 2) (er_var_eval M A rho 3))).
  apply (enq_term_unique rho (Var 0) (Var 1) (Var 2) (Var 3)).
  - exact (proj2 (ean_quotient_denote M classic A rho _ _ _ c d q
      (er_var_eval M A rho 0) (er_var_eval M A rho 1) (er_var_eval M A rho 2)) Hq).
  - exact (proj2 (ean_quotient_denote M classic A rho _ _ _ c d r
      (er_var_eval M A rho 0) (er_var_eval M A rho 1) (er_var_eval M A rho 3)) Hr).
Qed.

Theorem ean_quotient_total c d : ~ er_zero M d ->
  exists q, er_order M q c /\ ean_quotient M c d q.
Proof.
  intro Hd. apply (ean_definable_induction M classic HM
    (fun c => exists q, er_order M q c /\ ean_quotient M c d q)).
  - exists (bounded_exists (Var 0) (quotient_formula (Var 1) (Var 2) (Var 0))),
      (fun _ => d). split; [reflexivity|]. intro x.
    rewrite (enc_bounded_exists_denote M classic A _ (Var 0) _ x
      (er_var_eval M A (er_extend M x (fun _ => d)) 0)).
    assert (E : forall q, er_formula_denote M
      (er_extend M q (er_extend M x (fun _ => d)))
      (quotient_formula (Var 1) (Var 2) (Var 0)) <-> ean_quotient M x d q).
    { intro q. apply (ean_quotient_denote M classic A); apply er_var_eval, A. }
    setoid_rewrite E. reflexivity.
  - intros z Hz. exists z. split; [apply ean_order_reflexive; assumption|].
    apply (proj1 (ean_quotient_denote M classic A (fun _ => d) zero (Var 0) zero z d z
      Hz (er_var_eval M A (fun _ => d) 0) Hz)).
    apply enq_term_zero, (proj1 (enq_nonzero_term (fun _ => d) (Var 0) d
      (er_var_eval M A (fun _ => d) 0))), Hd.
  - intros x sx Hsx [q [_ Hq]]. pose (rho := enc_values M [x;d;q]).
    assert (D : ent_order M A rho one (Var 1)).
    { apply (proj1 (enq_nonzero_term rho (Var 1) d (er_var_eval M A rho 1))), Hd. }
    pose proof (proj2 (ean_quotient_denote M classic A rho _ _ _ x d q
      (er_var_eval M A rho 0) (er_var_eval M A rho 1) (er_var_eval M A rho 2)) Hq) as Q.
    destruct (enq_term_next rho (Var 0) (Var 1) (Var 2) D Q) as [Qnext|Qnext].
    + assert (R : ean_quotient M sx d q).
      { apply (proj1 (ean_quotient_denote M classic A rho (succ (Var 0)) (Var 1)
          (Var 2) sx d q (er_fn1_eval M rho 0 (Var 0) x sx
            (er_var_eval M A rho 0) Hsx) (er_var_eval M A rho 1)
            (er_var_eval M A rho 2))), Qnext. }
      exists q; split; [exact (ean_quotient_bound sx d q Hd R)|exact R].
    + destruct (er_unary_total M A 0 q) as [sq Hsq].
      assert (R : ean_quotient M sx d sq).
      { apply (proj1 (ean_quotient_denote M classic A rho (succ (Var 0)) (Var 1)
          (succ (Var 2)) sx d sq (er_fn1_eval M rho 0 (Var 0) x sx
            (er_var_eval M A rho 0) Hsx) (er_var_eval M A rho 1)
            (er_fn1_eval M rho 0 (Var 2) q sq (er_var_eval M A rho 2) Hsq))), Qnext. }
      exists sq; split; [exact (ean_quotient_bound sx d sq Hd R)|exact R].
Qed.

Lemma enq_term_decomposition rho c d q r :
  ent_equal M A rho c (add (mul q d) r) -> ~ ent_order M A rho d r ->
  er_formula_denote M rho (quotient_formula c d q).
Proof.
  intros E Hr. apply enq_formula. split.
  - setoid_rewrite E. apply ent_add_lower_left; assumption.
  - setoid_rewrite (ent_successor_mul M classic HM rho q d).
    setoid_rewrite E. intro H. apply Hr.
    exact (proj1 (ent_add_order_left M classic HM rho (mul q d) d r) H).
Qed.

Lemma enq_term_remainder rho c d q r :
  ent_equal M A rho c (add (mul q d) r) ->
  er_formula_denote M rho (quotient_formula c d q) -> ~ ent_order M A rho d r.
Proof.
  intros E Q. apply enq_formula in Q as [_ H]. intro Hd. apply H.
  setoid_rewrite (ent_successor_mul M classic HM rho q d). setoid_rewrite E.
  exact (proj2 (ent_add_order_left M classic HM rho (mul q d) d r) Hd).
Qed.

Theorem ean_decomposition_quotient c d q r p : er_multiplication M q d p ->
  er_addition M p r c -> ~ er_order M d r -> ean_quotient M c d q.
Proof.
  intros Hp Ha Hr. pose (rho := enc_values M [c;d;q;r]).
  apply (proj1 (ean_quotient_denote M classic A rho _ _ _ c d q
    (er_var_eval M A rho 0) (er_var_eval M A rho 1) (er_var_eval M A rho 2))).
  apply (enq_term_decomposition rho (Var 0) (Var 1) (Var 2) (Var 3)).
  - apply (er_eq_same_value M A rho _ _ c); [apply er_var_eval, A|].
    apply (er_fn2_eval M rho 0 _ _ p r c); [|apply er_var_eval, A|exact Ha].
    exact (er_fn2_eval M rho 1 _ _ q d p (er_var_eval M A rho 2)
      (er_var_eval M A rho 1) Hp).
  - unfold ent_order. now rewrite (er_le_values M A rho (Var 1) (Var 3) d r
      (er_var_eval M A rho 1) (er_var_eval M A rho 3)).
Qed.

Theorem ean_remainder_total c d : ~ er_zero M d ->
  exists r, er_order M r c /\ ean_remainder M c d r.
Proof.
  intro Hd. destruct (ean_quotient_total c d Hd) as [q [Hqc Q]].
  destruct Q as [p [sq [np [Hp [Hsq [Hnp [Hpc Hupper]]]]]]].
  destruct (ean_add_interval_bounded M classic HM p c Hpc) as [r [Hrc Ha]].
  exists r. split; [exact Hrc|]. split; [|exists q,p; auto].
  pose (rho := enc_values M [c;d;q;r]).
  rewrite <- (er_le_values M A rho (Var 1) (Var 3) d r
    (er_var_eval M A rho 1) (er_var_eval M A rho 3)).
  apply (enq_term_remainder rho (Var 0) (Var 1) (Var 2) (Var 3)).
  - apply (er_eq_same_value M A rho _ _ c); [apply er_var_eval, A|].
    apply (er_fn2_eval M rho 0 _ _ p r c); [|apply er_var_eval, A|exact Ha].
    exact (er_fn2_eval M rho 1 _ _ q d p (er_var_eval M A rho 2)
      (er_var_eval M A rho 1) Hp).
  - apply (proj2 (ean_quotient_denote M classic A rho _ _ _ c d q
      (er_var_eval M A rho 0) (er_var_eval M A rho 1) (er_var_eval M A rho 2))).
    exists p,sq,np; auto.
Qed.

Theorem ean_remainder_bound c d r : ean_remainder M c d r -> er_order M r c.
Proof.
  intros [_ [q [p [_ [Hp Ha]]]]]. pose (rho := enc_values M [p;r;c]).
  apply (proj1 (er_le_values M A rho (Var 1) (add (Var 0) (Var 1)) r c
    (er_var_eval M A rho 1) (er_fn2_eval M rho 0 _ _ p r c
      (er_var_eval M A rho 0) (er_var_eval M A rho 1) Ha))).
  apply ent_add_lower_right; assumption.
Qed.

Theorem ean_remainder_unique c d r s : ean_remainder M c d r ->
  ean_remainder M c d s -> er_equality M r s.
Proof.
  intros [Hr [q [p [_ [Hp Ha]]]]] [Hs [u [v [_ [Hv Hb]]]]].
  pose proof (ean_quotient_unique c d q u
    (ean_decomposition_quotient c d q r p Hp Ha Hr)
    (ean_decomposition_quotient c d u s v Hv Hb Hs)) as Equ.
  assert (Epv : er_equality M p v).
  { apply (er_binary_unique M A 1 u d p v); [|exact Hv].
    apply (proj1 (er_binary_proper M A 1 q u d d p p Equ
      (er_eq_refl M A d) (er_eq_refl M A p))), Hp. }
  pose (rho := enc_values M [p;r;s]).
  apply (proj1 (er_eq_values M A rho (Var 1) (Var 2) r s
    (er_var_eval M A rho 1) (er_var_eval M A rho 2))).
  apply (ent_add_cancel_left M classic HM rho (Var 0) (Var 1) (Var 2)).
  apply (er_eq_same_value M A rho _ _ c).
  - exact (er_fn2_eval M rho 0 _ _ p r c
      (er_var_eval M A rho 0) (er_var_eval M A rho 1) Ha).
  - apply (er_fn2_eval M rho 0 _ _ p s c); try apply er_var_eval, A.
    apply (proj2 (er_binary_proper M A 0 p v s s c c Epv
      (er_eq_refl M A s) (er_eq_refl M A c))), Hb.
Qed.

End Quotient.

Print Assumptions ean_quotient_denote.
Print Assumptions ean_remainder_denote.
Print Assumptions ean_quotient_total.
Print Assumptions ean_quotient_unique.
Print Assumptions ean_remainder_total.
Print Assumptions ean_remainder_unique.
