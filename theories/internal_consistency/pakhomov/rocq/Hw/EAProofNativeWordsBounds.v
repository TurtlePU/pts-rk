(** Each frozen Fork code is strictly larger than twice either child, in
    every original EA model.  This is the native resource bound used when
    passing from packet codes to half-code tower heights. *)
From Stdlib Require Import Setoid Morphisms Ring.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EANativeTermAlgebra EANativeTermOrder EANativeAddition EANativeAdditionOrder
  EANativeMultiplication EANativeCodingAlgebra EANativeQuotient
  EAProofSyntaxV1 EAProofNativeWordsFork EAProofNativeWordsAppend.
Unset Implicit Arguments.

Section NativeWordBounds.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Section Polynomial.
Variable rho : er_valuation M.
Add Ring eaw_bound_semiring : (ent_semiring_theory M classic HM rho).
Lemma eaw_twice_exp a : ent_equal M A rho (mul (succ one) a) (add a a).
Proof. setoid_rewrite (ent_successor_as_add_one M HM rho one). unfold A. ring. Qed.
Lemma eaw_three_split b e : ent_equal M A rho
  (add (add b b) e) (add (add b e) b).
Proof. unfold A. ring. Qed.
Lemma eaw_three_product e : ent_equal M A rho
  (mul (add one (succ one)) e) (add (add e e) e).
Proof. setoid_rewrite (ent_successor_as_add_one M HM rho one). unfold A. ring. Qed.
End Polynomial.

Lemma eaw_fork_twice_term rho a b na nb c :
  er_formula_denote M rho (eap_word_length_formula a na) ->
  er_formula_denote M rho (eap_append_formula (add a (mul (succ one) (exp2 na))) b nb c) ->
  ~ent_order M A rho c (add a a) /\ ~ent_order M A rho c (add b b).
Proof.
  intros Hlen Happ. pose (prefix := add a (mul (succ one) (exp2 na))).
  pose proof (eaw_append_quotient M classic HM rho prefix b nb c Happ) as Hquo.
  apply (enq_formula M classic HM) in Hquo as [Hmul _].
  apply (eaw_append_exposed M classic HM) in Happ as [_ [Hblen E]].
  unfold eap_word_length_formula in Hlen, Hblen.
  apply (er_and_denote M classic) in Hlen as [Hla Hua].
  apply (er_and_denote M classic) in Hblen as [Hlb Hub].
  change (ent_order M A rho (exp2 na) a) in Hla.
  change (~ent_order M A rho (exp2 (succ na)) a) in Hua.
  change (~ent_order M A rho (exp2 (succ nb)) b) in Hub.
  setoid_rewrite (ent_exp_successor M HM rho na) in Hua.
  setoid_rewrite (ent_exp_successor M HM rho nb) in Hub.
  assert (Hprefix : ent_order M A rho prefix c).
  { exact (ent_order_transitive M classic HM rho prefix (mul prefix (exp2 nb)) c
      (ent_mul_self_lower M classic HM rho prefix (exp2 nb) (ent_exp_positive M classic HM rho nb)) Hmul). }
  split.
  - intro Hc. apply Hua.
    apply (proj1 (ent_add_order_left M classic HM rho a (add (exp2 na) (exp2 na)) a)).
    pose proof (ent_order_transitive M classic HM rho prefix c (add a a) Hprefix Hc) as H.
    unfold prefix in H. setoid_rewrite (eaw_twice_exp rho (exp2 na)) in H. exact H.
  - assert (Ha : ent_order M A rho one a).
    { exact (ent_order_transitive M classic HM rho one (exp2 na) a
        (ent_exp_positive M classic HM rho na) Hla). }
    assert (Htwo : ent_order M A rho (succ one) (mul (succ one) (exp2 na))).
    { exact (ent_mul_self_lower M classic HM rho (succ one) (exp2 na)
        (ent_exp_positive M classic HM rho na)). }
    assert (Hthree : ent_order M A rho (add one (succ one)) prefix).
    { exact (ent_add_monotone M classic HM rho one (succ one) a (mul (succ one) (exp2 na)) Ha Htwo). }
    intro Hc. apply Hub.
    apply (proj1 (ent_add_order_right M classic HM rho (add (exp2 nb) (exp2 nb)) b (exp2 nb))).
    assert (Hupper : ent_order M A rho (mul prefix (exp2 nb)) (add b (exp2 nb))).
    { apply (proj1 (ent_add_order_right M classic HM rho (mul prefix (exp2 nb)) (add b (exp2 nb)) b)).
      pose proof (proj2 (ent_add_order_right M classic HM rho c (add b b) (exp2 nb)) Hc) as Hsum.
      setoid_rewrite E in Hsum. setoid_rewrite (eaw_three_split rho b (exp2 nb)) in Hsum. exact Hsum. }
    pose proof (ent_order_transitive M classic HM rho (mul (add one (succ one)) (exp2 nb))
      (mul prefix (exp2 nb)) (add b (exp2 nb))
      (ent_mul_monotone_right M classic HM rho (add one (succ one)) prefix (exp2 nb) Hthree) Hupper) as H.
    setoid_rewrite (eaw_three_product rho (exp2 nb)) in H. exact H.
Qed.

Theorem eaw_fork_twice rho ta tb tc a b c aa bb :
  er_term_denote M rho ta a -> er_term_denote M rho tb b -> er_term_denote M rho tc c ->
  er_addition M a a aa -> er_addition M b b bb ->
  er_formula_denote M rho (eap_fork_formula ta tb tc) ->
  ~er_order M c aa /\ ~er_order M c bb.
Proof.
  intros Ha Hb Hc Haa Hbb. unfold eap_fork_formula.
  rewrite (enc_bounded_exists_denote M classic A rho ta _ a Ha).
  intros [na [_ H]].
  rewrite (enc_bounded_exists_denote M classic A (er_extend M na rho) (ren_term S tb) _ b ltac:(enc_eval A)) in H.
  destruct H as [nb [_ H]]. apply (er_and_denote M classic) in H as [Hlen Happ].
  destruct (eaw_fork_twice_term (er_extend M nb (er_extend M na rho))
    (ren_term S (ren_term S ta)) (ren_term S (ren_term S tb)) (Var 1) (Var 0)
    (ren_term S (ren_term S tc)) Hlen Happ) as [Hca Hcb].
  unfold ent_order in Hca, Hcb.
  rewrite (er_le_values M A (er_extend M nb (er_extend M na rho))
    (ren_term S (ren_term S tc)) (add (ren_term S (ren_term S ta)) (ren_term S (ren_term S ta))) c aa
    ltac:(enc_eval A) ltac:(enc_eval A)) in Hca.
  rewrite (er_le_values M A (er_extend M nb (er_extend M na rho))
    (ren_term S (ren_term S tc)) (add (ren_term S (ren_term S tb)) (ren_term S (ren_term S tb))) c bb
    ltac:(enc_eval A) ltac:(enc_eval A)) in Hcb. auto.
Qed.

End NativeWordBounds.
Print Assumptions eaw_fork_twice_term.
Print Assumptions eaw_fork_twice.
