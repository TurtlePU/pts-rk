(** Native word-length and cancellation laws used by typed parsing.  Carrier
    words may be nonstandard; no external decoding appears in these proofs. *)
From Stdlib Require Import Setoid Morphisms Ring.
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EANativeOrder EANativeCodingSyntax EANativeEvalTactics
  EANativeTermAlgebra EANativeTermOrder EANativeAddition EANativeAdditionOrder
  EANativeMultiplication EANativeCodingAlgebra EANativeQuotient
  EAProofSyntaxV1 EAProofNativeWords EAProofNativeWordsFork EAProofNativeWordsAppend.
Unset Implicit Arguments.

Section NativeSyntaxWords.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eas_length_exposed rho c n :
  er_formula_denote M rho (eap_word_length_formula c n) <->
  ent_order M A rho (exp2 n) c /\ ~ent_order M A rho (exp2 (succ n)) c.
Proof. unfold eap_word_length_formula. apply er_and_denote, classic. Qed.

Lemma eas_length_term_unique rho c m n :
  er_formula_denote M rho (eap_word_length_formula c m) ->
  er_formula_denote M rho (eap_word_length_formula c n) -> ent_equal M A rho m n.
Proof.
  destruct (er_term_total M A rho c) as [cv Hc],
    (er_term_total M A rho m) as [mv Hm], (er_term_total M A rho n) as [nv Hn].
  rewrite (eaw_length_denote M classic HM rho c m cv mv Hc Hm),
    (eaw_length_denote M classic HM rho c n cv nv Hc Hn).
  intros H1 H2. apply (proj2 (er_eq_values M A rho m n mv nv Hm Hn)).
  exact (eaw_length_unique M classic HM cv mv nv H1 H2).
Qed.

Lemma eas_length_term_proper rho a b m n : ent_equal M A rho a b -> ent_equal M A rho m n ->
  (er_formula_denote M rho (eap_word_length_formula a m) <->
   er_formula_denote M rho (eap_word_length_formula b n)).
Proof. intros E F. rewrite !eas_length_exposed. now setoid_rewrite E; setoid_rewrite F. Qed.

Lemma eas_append_term_proper rho a b n c a' b' n' c' :
  ent_equal M A rho a a' -> ent_equal M A rho b b' ->
  ent_equal M A rho n n' -> ent_equal M A rho c c' ->
  (er_formula_denote M rho (eap_append_formula a b n c) <->
   er_formula_denote M rho (eap_append_formula a' b' n' c')).
Proof.
  intros Ea Eb En Ec. rewrite !(eaw_append_exposed M classic HM), !eas_length_exposed.
  now setoid_rewrite Ea; setoid_rewrite Eb; setoid_rewrite En; setoid_rewrite Ec.
Qed.

Section Polynomial.
Variable rho : er_valuation M.
Add Ring eas_syntax_semiring : (ent_semiring_theory M classic HM rho).
Lemma eas_exponent_sum_successor a b : ent_equal M A rho
  (exp2 (succ (add a b))) (mul (exp2 (succ a)) (exp2 b)).
Proof.
  setoid_rewrite (ent_exp_successor M HM rho).
  setoid_rewrite (ent_exp_add M classic HM rho). unfold A. ring.
Qed.
End Polynomial.

Theorem eas_append_length rho a b na nb c :
  er_formula_denote M rho (eap_word_length_formula a na) ->
  er_formula_denote M rho (eap_append_formula a b nb c) ->
  er_formula_denote M rho (eap_word_length_formula c (add na nb)).
Proof.
  intros Hla Happ. apply eas_length_exposed in Hla as [Hlow Hhigh].
  pose proof (eaw_append_quotient M classic HM rho a b nb c Happ) as Hq.
  apply (enq_formula M classic HM) in Hq as [Hql Hqu]. apply eas_length_exposed. split.
  - setoid_rewrite (ent_exp_add M classic HM rho na nb).
    exact (ent_order_transitive M classic HM rho (mul (exp2 na) (exp2 nb))
      (mul a (exp2 nb)) c
      (ent_mul_monotone_right M classic HM rho (exp2 na) a (exp2 nb) Hlow) Hql).
  - setoid_rewrite (eas_exponent_sum_successor rho na nb).
    intro H. apply Hqu. apply (ent_order_transitive M classic HM rho
      (mul (succ a) (exp2 nb)) (mul (exp2 (succ na)) (exp2 nb)) c); [|exact H].
    apply (ent_mul_monotone_right M classic HM rho (succ a) (exp2 (succ na)) (exp2 nb)).
    exact (proj1 (ent_strict_order M classic HM rho a (exp2 (succ na))) Hhigh).
Qed.

Theorem eas_append_left_cancel rho a b b' na n n' c :
  er_formula_denote M rho (eap_word_length_formula a na) ->
  er_formula_denote M rho (eap_append_formula a b n c) ->
  er_formula_denote M rho (eap_append_formula a b' n' c) ->
  ent_equal M A rho n n' /\ ent_equal M A rho b b'.
Proof.
  intros Hla H H'.
  pose proof (eas_length_term_unique rho c (add na n) (add na n')
    (eas_append_length rho a b na n c Hla H)
    (eas_append_length rho a b' na n' c Hla H')) as E.
  apply (ent_add_cancel_left M classic HM rho na n n') in E. split; [exact E|].
  assert (Hsame : er_formula_denote M rho (eap_append_formula a b' n c)).
  { apply (proj2 (eas_append_term_proper rho a b' n c a b' n' c
      ltac:(reflexivity) ltac:(reflexivity) E ltac:(reflexivity))). exact H'. }
  exact (proj2 (eaw_append_split_unique M classic HM rho a b a b' n c H Hsame)).
Qed.

End NativeSyntaxWords.
Print Assumptions eas_append_length.
Print Assumptions eas_append_left_cancel.
