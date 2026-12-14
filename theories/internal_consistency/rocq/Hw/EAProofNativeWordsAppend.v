(** Appending a frozen sentinel word is ordinary Euclidean shifting.  In
    particular, a specified right payload length determines both pieces. *)
From Stdlib Require Import Setoid Morphisms Ring.
From Hw Require Import Syntax Theories ArithmeticGraphs
  EARelationalSemantics EANativeTermAlgebra EANativeTermOrder
  EANativeAddition EANativeAdditionOrder EANativeMultiplication
  EANativeCodingAlgebra EANativeQuotient EAProofSyntaxV1 EAProofNativeWordsFork.
Unset Implicit Arguments.

Section NativeAppend.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Section Polynomial.
Variable rho : er_valuation M.
Add Ring eaw_append_semiring : (ent_semiring_theory M classic HM rho).
Lemma eaw_append_successor_polynomial a d : ent_equal M A rho
  (add (mul (succ a) d) d) (add (mul a d) (add d d)).
Proof. setoid_rewrite (ent_successor_as_add_one M HM rho a). unfold A. ring. Qed.
End Polynomial.

Theorem eaw_append_quotient rho a b n c :
  er_formula_denote M rho (eap_append_formula a b n c) ->
  er_formula_denote M rho (quotient_formula c (exp2 n) a).
Proof.
  rewrite (eaw_append_exposed M classic HM rho a b n c). intros [Ha [Hlen E]].
  unfold eap_word_length_formula in Hlen. apply (er_and_denote M classic) in Hlen as [Hlow Hhigh].
  change (ent_order M A rho (exp2 n) b) in Hlow.
  change (~ent_order M A rho (exp2 (succ n)) b) in Hhigh.
  setoid_rewrite (ent_exp_successor M HM rho n) in Hhigh.
  apply (proj2 (enq_formula M classic HM rho c (exp2 n) a)). split.
  - apply (proj1 (ent_add_order_right M classic HM rho (mul a (exp2 n)) c (exp2 n))).
    setoid_rewrite E.
    exact (proj2 (ent_add_order_left M classic HM rho (mul a (exp2 n)) (exp2 n) b) Hlow).
  - intro H. apply Hhigh.
    apply (proj1 (ent_add_order_left M classic HM rho (mul a (exp2 n))
      (add (exp2 n) (exp2 n)) b)).
    pose proof (proj2 (ent_add_order_right M classic HM rho (mul (succ a) (exp2 n)) c (exp2 n)) H) as Hsum.
    setoid_rewrite E in Hsum. setoid_rewrite (eaw_append_successor_polynomial rho a (exp2 n)) in Hsum.
    exact Hsum.
Qed.

Theorem eaw_append_split_unique rho a b a' b' n c :
  er_formula_denote M rho (eap_append_formula a b n c) ->
  er_formula_denote M rho (eap_append_formula a' b' n c) ->
  ent_equal M A rho a a' /\ ent_equal M A rho b b'.
Proof.
  intros H H'. assert (Ea : ent_equal M A rho a a').
  { exact (enq_term_unique M classic HM rho c (exp2 n) a a'
      (eaw_append_quotient rho a b n c H) (eaw_append_quotient rho a' b' n c H')). }
  split; [exact Ea|]. apply (eaw_append_exposed M classic HM) in H as [_ [_ E]].
  apply (eaw_append_exposed M classic HM) in H' as [_ [_ E']]. setoid_rewrite <- Ea in E'.
  apply (ent_add_cancel_left M classic HM rho (mul a (exp2 n)) b b').
  transitivity (add c (exp2 n)); [now symmetry|exact E'].
Qed.

End NativeAppend.
Print Assumptions eaw_append_quotient.
Print Assumptions eaw_append_split_unique.
