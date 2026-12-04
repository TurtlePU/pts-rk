(** Small compositional guards for finite typed axiom contexts. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs EAProofSyntaxPatterns
  EAProofSyntaxH EAProofSyntaxHGuards EAProofPredicateHilbertBindings
  EAProofPredicateAxiomContexts EAProofPredicateDirectAxioms.
Unset Implicit Arguments.

Lemma eap_axiom_lift_scoped k n t : scoped_term (n+k) (eph_lift k t) = scoped_term n t.
Proof.
  induction k; cbn [eph_lift]; [now rewrite Nat.add_0_r|].
  rewrite Nat.add_succ_r, arithmetic_scoped_lift. exact IHk.
Qed.
Lemma eap_guard_and_language p q : formula_wf TEA p = true -> formula_wf TEA q = true ->
  formula_wf TEA (And p q) = true.
Proof. unfold And. cbn [formula_wf]. intros H K. now rewrite H,K. Qed.
Lemma eap_guard_and_scoped k p q : scoped k p = true -> scoped k q = true -> scoped k (And p q) = true.
Proof. unfold And. cbn [scoped]. intros H K. now rewrite H,K. Qed.
Lemma eap_guard_or_language p q : formula_wf TEA p = true -> formula_wf TEA q = true ->
  formula_wf TEA (Or p q) = true.
Proof. unfold Or. cbn [formula_wf]. intros H K. now rewrite H,K. Qed.
Lemma eap_guard_or_scoped k p q : scoped k p = true -> scoped k q = true -> scoped k (Or p q) = true.
Proof. unfold Or. cbn [scoped]. intros H K. now rewrite H,K. Qed.

Lemma eap_fields_scoped k n G :
  (forall m t, scoped_term m t = true -> scoped m (G t) = true) ->
  k <= n -> scoped n (eap_fields_formula k G) = true.
Proof.
  intros HG. induction k; intro Hkn; cbn [eap_fields_formula]; [reflexivity|].
  apply eap_guard_and_scoped.
  - apply HG. cbn [scoped_term]. apply Nat.ltb_lt. lia.
  - apply IHk. lia.
Qed.

Lemma eap_context_scoped X enc wf (ctx : @eap_axiom_context X enc wf) G n tag claim :
  (forall k t, scoped_term k t = true -> scoped k (G t) = true) ->
  scoped_term n tag = true -> scoped_term n claim = true ->
  scoped n (eap_context_formula ctx G tag claim) = true.
Proof.
  intros HG Htag Hclaim. apply eph_exists_scoped.
  - cbn [add scoped_term]. now rewrite Htag,Hclaim.
  - unfold eap_context_matrix. apply eap_guard_and_scoped.
    + apply eap_fields_scoped; [exact HG|lia].
    + apply eap_guard_and_scoped; apply eap_pattern_scoped;
        try (intro i; reflexivity); try (rewrite eap_axiom_lift_scoped; assumption);
        intro i; cbn [scoped_term]; apply Nat.ltb_lt;
        pose proof (eap_slot_bound i (eac_count_positive ctx)); lia.
Qed.

Lemma eap_prop_axiom_language k tag claim : term_wf TEA tag = true -> term_wf TEA claim = true ->
  formula_wf TEA (eap_prop_axiom_formula k tag claim) = true.
Proof. intros. apply eap_context_language; [exact (eap_h_diagram_language false)|assumption|assumption]. Qed.
Lemma eap_term_axiom_language k tag claim : term_wf TEA tag = true -> term_wf TEA claim = true ->
  formula_wf TEA (eap_term_axiom_formula k tag claim) = true.
Proof. intros. apply eap_context_language; [exact (eap_h_diagram_language true)|assumption|assumption]. Qed.
Lemma eap_prop_axiom_scoped k n tag claim : scoped_term n tag = true -> scoped_term n claim = true ->
  scoped n (eap_prop_axiom_formula k tag claim) = true.
Proof. intros. apply eap_context_scoped; [exact (eap_h_diagram_scoped false)|assumption|assumption]. Qed.
Lemma eap_term_axiom_scoped k n tag claim : scoped_term n tag = true -> scoped_term n claim = true ->
  scoped n (eap_term_axiom_formula k tag claim) = true.
Proof. intros. apply eap_context_scoped; [exact (eap_h_diagram_scoped true)|assumption|assumption]. Qed.

Lemma eap_direct_axiom_language tag claim : term_wf TEA tag = true -> term_wf TEA claim = true ->
  formula_wf TEA (eap_direct_axiom_formula tag claim) = true.
Proof.
  intros Htag Hclaim. unfold eap_direct_axiom_formula. repeat first [assumption |
    match goal with
    | |- formula_wf TEA (eap_prop_axiom_formula _ _ _) = true => apply eap_prop_axiom_language
    | |- formula_wf TEA (eap_term_axiom_formula _ _ _) = true => apply eap_term_axiom_language
    | |- formula_wf TEA (Or _ _) = true => apply eap_guard_or_language
    end].
Qed.
Lemma eap_direct_axiom_scoped n tag claim : scoped_term n tag = true -> scoped_term n claim = true ->
  scoped n (eap_direct_axiom_formula tag claim) = true.
Proof.
  intros Htag Hclaim. unfold eap_direct_axiom_formula. repeat first [assumption |
    match goal with
    | |- scoped _ (eap_prop_axiom_formula _ _ _) = true => apply eap_prop_axiom_scoped
    | |- scoped _ (eap_term_axiom_formula _ _ _) = true => apply eap_term_axiom_scoped
    | |- scoped _ (Or _ _) = true => apply eap_guard_or_scoped
    end].
Qed.

Print Assumptions eap_direct_axiom_language.
Print Assumptions eap_direct_axiom_scoped.
