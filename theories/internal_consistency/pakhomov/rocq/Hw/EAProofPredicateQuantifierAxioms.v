(** Exact bounded graphs of the two syntax-transforming logical axioms.
    The replacement term in LInstantiate is raw: only its generated claim
    is required to be in H, exactly as in the frozen axiom checker. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics TraceFormulas EAProofSyntaxAtoms EAProofSyntaxPatterns
  EAProofSyntaxH EAProofSyntaxHCorrect EAProofSyntaxHConstructors
  EAProofSyntaxTransformConstructors EAProofSyntaxTransformTerm
  EAProofSyntaxTransformTermInstances EAProofSyntaxTransformFormula
  EAProofSyntaxTransformFormulaCorrect EAProofSyntaxTransformRenaming
  EAProofSyntaxTransformSubstitution EAProofPredicateHilbertBindings
  EAProofPredicateDirectAxioms.
Set Implicit Arguments.
Open Scope N_scope.

Definition eapq_two {X : Type} (a b : X) i := match i with O => a | _ => b end.
Definition eapq_three {X : Type} (a b c : X) i :=
  match i with O => a | S O => b | _ => c end.

Definition eap_vacuous_tag_pattern := eap_pat_tag 4 (EAPCode 0).
Definition eap_vacuous_claim_pattern := eap_pat_imp (EAPCode 0) (eap_pat_all (EAPCode 1)).
Definition eap_instantiate_tag_pattern := eap_pat_tag 5 (EAPFork (EAPCode 0) (EAPCode 1)).
Definition eap_instantiate_claim_pattern := eap_pat_imp (eap_pat_all (EAPCode 0)) (EAPCode 2).

Definition eap_vacuous_matrix tag claim pv pr :=
  And (eapt_ren_formula zero pv pr)
    (And (eap_pattern_formula eap_vacuous_tag_pattern (eapq_two pv pr) (fun _ => zero) tag)
      (eap_pattern_formula eap_vacuous_claim_pattern (eapq_two pv pr) (fun _ => zero) claim)).
Definition eap_vacuous_axiom_formula tag claim := eph_exists 2 (add tag claim)
  (eap_vacuous_matrix (eph_lift 2 tag) (eph_lift 2 claim) (Var 1) (Var 0)).

Definition eap_instantiate_matrix tag claim pv tv ps :=
  And (eapt_subst0_formula tv pv ps)
    (And (eap_h_formula_graph ps)
      (And (eap_pattern_formula eap_instantiate_tag_pattern (eapq_three pv tv ps) (fun _ => zero) tag)
        (eap_pattern_formula eap_instantiate_claim_pattern (eapq_three pv tv ps) (fun _ => zero) claim))).
Definition eap_instantiate_axiom_formula tag claim := eph_exists 3 (add tag claim)
  (eap_instantiate_matrix (eph_lift 3 tag) (eph_lift 3 claim) (Var 2) (Var 1) (Var 0)).

Lemma eapq_ren_bounded cutoff source output : bounded (eapt_ren_formula cutoff source output).
Proof. apply eapt_formula_graph_bounded, eapt_rename_variable_bounded. Qed.
Lemma eapq_subst_bounded replacement source output : bounded (eapt_subst0_formula replacement source output).
Proof. apply arithmetic_bounded_and;
  [apply eapt_term_graph_bounded, eapt_lift_variable_bounded
   |apply eapt_formula_graph_bounded, eapt_subst_variable_bounded]. Qed.
Local Ltac eapq_bound := repeat first
  [apply eapq_ren_bounded | apply eapq_subst_bounded | apply eap_h_diagram_bounded
   |apply eap_pattern_bounded | apply arithmetic_bounded_and].
Lemma eap_vacuous_matrix_bounded tag claim pv pr : bounded (eap_vacuous_matrix tag claim pv pr).
Proof. unfold eap_vacuous_matrix. eapq_bound. Qed.
Lemma eap_instantiate_matrix_bounded tag claim pv tv ps : bounded (eap_instantiate_matrix tag claim pv tv ps).
Proof. unfold eap_instantiate_matrix. eapq_bound. Qed.
Lemma eap_vacuous_axiom_bounded tag claim : bounded (eap_vacuous_axiom_formula tag claim).
Proof. apply eph_exists_bounded, eap_vacuous_matrix_bounded. Qed.
Lemma eap_instantiate_axiom_bounded tag claim : bounded (eap_instantiate_axiom_formula tag claim).
Proof. apply eph_exists_bounded, eap_instantiate_matrix_bounded. Qed.

Lemma eap_vacuous_tag_tree p :
  eap_pattern_tree (fun i => enc_formula (eapq_two p (ren S p) i)) (fun _ => 0%nat)
    eap_vacuous_tag_pattern = enc_axiom (LVacuous p).
Proof. reflexivity. Qed.
Lemma eap_vacuous_claim_tree p :
  eap_pattern_tree (fun i => enc_formula (eapq_two p (ren S p) i)) (fun _ => 0%nat)
    eap_vacuous_claim_pattern = enc_formula (Imp p (All (ren S p))).
Proof. reflexivity. Qed.
Definition eap_instantiate_trees p t :=
  eapq_three (enc_formula p) (enc_term t) (enc_formula (subst0 t p)).
Lemma eap_instantiate_tag_tree p t :
  eap_pattern_tree (eap_instantiate_trees p t) (fun _ => 0%nat)
    eap_instantiate_tag_pattern = enc_axiom (LInstantiate p t).
Proof. reflexivity. Qed.
Lemma eap_instantiate_claim_tree p t :
  eap_pattern_tree (eap_instantiate_trees p t) (fun _ => 0%nat)
    eap_instantiate_claim_pattern = enc_formula (Imp (All p) (subst0 t p)).
Proof. reflexivity. Qed.

Lemma eap_vacuous_matrix_denote rho tag claim pv pr :
  formula_denote rho (eap_vacuous_matrix tag claim pv pr) <->
  exists p, formula_wf TH p = true /\
    term_denote rho pv = eapt_formcode p /\ term_denote rho pr = eapt_formcode (ren S p) /\
    term_denote rho tag = word_code (tree_bits (enc_axiom (LVacuous p))) /\
    term_denote rho claim = word_code (tree_bits (enc_formula (Imp p (All (ren S p))))).
Proof.
  unfold eap_vacuous_matrix. do 2 (rewrite conjunction_denote by
    (apply bounded_formula_denote_dec; eapq_bound)).
  rewrite eapt_ren_formula_shift. split.
  - intros [[p [Hp [Hpv Hpr]]] [Htag Hclaim]].
    assert (HC : forall i, term_denote rho (eapq_two pv pr i) =
      word_code (tree_bits (enc_formula (eapq_two p (ren S p) i)))).
    { intros [|i]; assumption. }
    apply (proj1 (@eap_pattern_correct rho eap_vacuous_tag_pattern (eapq_two pv pr)
      (fun _ => zero) (fun i => enc_formula (eapq_two p (ren S p) i)) (fun _ => 0%nat)
      tag HC ltac:(reflexivity))) in Htag.
    apply (proj1 (@eap_pattern_correct rho eap_vacuous_claim_pattern (eapq_two pv pr)
      (fun _ => zero) (fun i => enc_formula (eapq_two p (ren S p) i)) (fun _ => 0%nat)
      claim HC ltac:(reflexivity))) in Hclaim.
    rewrite eap_vacuous_tag_tree in Htag. rewrite eap_vacuous_claim_tree in Hclaim.
    exists p. auto 7.
  - intros (p & Hp & Hpv & Hpr & Htag & Hclaim). split; [exists p; auto |].
    assert (HC : forall i, term_denote rho (eapq_two pv pr i) =
      word_code (tree_bits (enc_formula (eapq_two p (ren S p) i)))).
    { intros [|i]; assumption. }
    split.
    + apply (proj2 (@eap_pattern_correct rho eap_vacuous_tag_pattern (eapq_two pv pr)
        (fun _ => zero) (fun i => enc_formula (eapq_two p (ren S p) i)) (fun _ => 0%nat)
        tag HC ltac:(reflexivity))). now rewrite eap_vacuous_tag_tree.
    + apply (proj2 (@eap_pattern_correct rho eap_vacuous_claim_pattern (eapq_two pv pr)
        (fun _ => zero) (fun i => enc_formula (eapq_two p (ren S p) i)) (fun _ => 0%nat)
        claim HC ltac:(reflexivity))). now rewrite eap_vacuous_claim_tree.
Qed.

Lemma eap_instantiate_matrix_denote rho tag claim pv tv ps :
  formula_denote rho (eap_instantiate_matrix tag claim pv tv ps) <->
  exists p t, formula_wf TH p = true /\ formula_wf TH (subst0 t p) = true /\
    term_denote rho pv = eapt_formcode p /\ term_denote rho tv = eapt_termcode t /\
    term_denote rho ps = eapt_formcode (subst0 t p) /\
    term_denote rho tag = word_code (tree_bits (enc_axiom (LInstantiate p t))) /\
    term_denote rho claim = word_code (tree_bits (enc_formula (Imp (All p) (subst0 t p)))).
Proof.
  unfold eap_instantiate_matrix. do 3 (rewrite conjunction_denote by
    (apply bounded_formula_denote_dec; eapq_bound)).
  rewrite eapt_subst0_correct, eap_h_formula_correct. split.
  - intros [[t [p [Htv [Hp [Hpv Hps]]]]] [[q [Hq Hcq]] [Htag Hclaim]]].
    change (term_denote rho ps = eapt_formcode q) in Hcq.
    assert (q=subst0 t p) by (apply eapt_formcode_injective; congruence). subst q.
    assert (HC : forall i, term_denote rho (eapq_three pv tv ps i) =
      word_code (tree_bits (eap_instantiate_trees p t i))).
    { intros [|[|i]]; assumption. }
    apply (proj1 (@eap_pattern_correct rho eap_instantiate_tag_pattern (eapq_three pv tv ps)
      (fun _ => zero) (eap_instantiate_trees p t) (fun _ => 0%nat) tag HC ltac:(reflexivity))) in Htag.
    apply (proj1 (@eap_pattern_correct rho eap_instantiate_claim_pattern (eapq_three pv tv ps)
      (fun _ => zero) (eap_instantiate_trees p t) (fun _ => 0%nat) claim HC ltac:(reflexivity))) in Hclaim.
    rewrite eap_instantiate_tag_tree in Htag. rewrite eap_instantiate_claim_tree in Hclaim.
    exists p, t. auto 9.
  - intros (p & t & Hp & Hs & Hpv & Htv & Hps & Htag & Hclaim).
    split; [exists t, p; auto |]. split; [exists (subst0 t p); auto |].
    assert (HC : forall i, term_denote rho (eapq_three pv tv ps i) =
      word_code (tree_bits (eap_instantiate_trees p t i))).
    { intros [|[|i]]; assumption. }
    split.
    + apply (proj2 (@eap_pattern_correct rho eap_instantiate_tag_pattern (eapq_three pv tv ps)
        (fun _ => zero) (eap_instantiate_trees p t) (fun _ => 0%nat) tag HC ltac:(reflexivity))).
      now rewrite eap_instantiate_tag_tree.
    + apply (proj2 (@eap_pattern_correct rho eap_instantiate_claim_pattern (eapq_three pv tv ps)
        (fun _ => zero) (eap_instantiate_trees p t) (fun _ => 0%nat) claim HC ltac:(reflexivity))).
      now rewrite eap_instantiate_claim_tree.
Qed.

Lemma eap_vacuous_field_bounds p :
  eapt_formcode p <= word_code (tree_bits (enc_axiom (LVacuous p))) /\
  eapt_formcode (ren S p) <= word_code (tree_bits (enc_formula (Imp p (All (ren S p))))).
Proof. split; apply eap_subtree_bound; cbn [enc_axiom enc_formula];
  eauto 8 using EAPSubSelf, EAPSubLeft, EAPSubRight. Qed.
Lemma eap_instantiate_field_bounds p t :
  eapt_formcode p <= word_code (tree_bits (enc_axiom (LInstantiate p t))) /\
  eapt_termcode t <= word_code (tree_bits (enc_axiom (LInstantiate p t))) /\
  eapt_formcode (subst0 t p) <= word_code (tree_bits (enc_formula (Imp (All p) (subst0 t p)))).
Proof. repeat split; apply eap_subtree_bound; cbn [enc_axiom enc_formula];
  eauto 8 using EAPSubSelf, EAPSubLeft, EAPSubRight. Qed.

Theorem eap_vacuous_axiom_correct rho tag claim :
  formula_denote rho (eap_vacuous_axiom_formula tag claim) <->
  exists p, formula_wf TH p = true /\
    term_denote rho tag = word_code (tree_bits (enc_axiom (LVacuous p))) /\
    term_denote rho claim = word_code (tree_bits (enc_formula (Imp p (All (ren S p))))).
Proof.
  unfold eap_vacuous_axiom_formula. rewrite eph_exists_denote by apply eap_vacuous_matrix_bounded.
  cbn [eph_witnesses]. setoid_rewrite eap_vacuous_matrix_denote.
  cbn [term_denote eph_lift extend_valuation add arithmetic_fn2]. repeat setoid_rewrite term_denote_lift.
  split.
  - intros (pv & Bpv & pr & Bpr & p & Hp & Hpv & Hpr & Htag & Hclaim). exists p. auto.
  - intros (p & Hp & Htag & Hclaim). destruct (eap_vacuous_field_bounds p) as [Bp Bpr].
    rewrite <- Htag in Bp. rewrite <- Hclaim in Bpr.
    exists (eapt_formcode p). split; [lia |]. exists (eapt_formcode (ren S p)). split; [lia |].
    exists p. auto 7.
Qed.

Theorem eap_instantiate_axiom_correct rho tag claim :
  formula_denote rho (eap_instantiate_axiom_formula tag claim) <->
  exists p t, formula_wf TH p = true /\ formula_wf TH (subst0 t p) = true /\
    term_denote rho tag = word_code (tree_bits (enc_axiom (LInstantiate p t))) /\
    term_denote rho claim = word_code (tree_bits (enc_formula (Imp (All p) (subst0 t p)))).
Proof.
  unfold eap_instantiate_axiom_formula. rewrite eph_exists_denote by apply eap_instantiate_matrix_bounded.
  cbn [eph_witnesses]. setoid_rewrite eap_instantiate_matrix_denote.
  cbn [term_denote eph_lift extend_valuation add arithmetic_fn2]. repeat setoid_rewrite term_denote_lift.
  split.
  - intros (pv & Bpv & tv & Btv & ps & Bps & p & t & Hp & Hs & Hpv & Htv & Hps & Htag & Hclaim).
    exists p, t. auto.
  - intros (p & t & Hp & Hs & Htag & Hclaim).
    destruct (eap_instantiate_field_bounds p t) as (Bp & Bt & Bs).
    rewrite <- Htag in Bp, Bt. rewrite <- Hclaim in Bs.
    exists (eapt_formcode p). split; [lia |]. exists (eapt_termcode t). split; [lia |].
    exists (eapt_formcode (subst0 t p)). split; [lia |]. exists p, t. auto 9.
Qed.

Lemma eap_vacuous_accepted p : formula_wf TH p = true ->
  axiom_formula THFinite (LVacuous p) = Some (Imp p (All (ren S p))).
Proof.
  intro Hp. unfold axiom_formula. cbn [raw_axiom]. rewrite eap_hfinite_formula_language.
  cbn [formula_wf]. rewrite formula_wf_ren, Hp. reflexivity.
Qed.
Lemma eap_instantiate_accepted p t : formula_wf TH p = true -> formula_wf TH (subst0 t p) = true ->
  axiom_formula THFinite (LInstantiate p t) = Some (Imp (All p) (subst0 t p)).
Proof.
  intros Hp Hs. unfold axiom_formula. cbn [raw_axiom]. rewrite eap_hfinite_formula_language.
  cbn [formula_wf]. rewrite Hp, Hs. reflexivity.
Qed.
Lemma eap_vacuous_from_accepted rho p q tc cc :
  term_denote rho tc = word_code (tree_bits (enc_axiom (LVacuous p))) ->
  term_denote rho cc = word_code (tree_bits (enc_formula q)) ->
  axiom_formula THFinite (LVacuous p) = Some q ->
  formula_denote rho (eap_vacuous_axiom_formula tc cc).
Proof.
  intros Htc Hcc Hax. unfold axiom_formula in Hax. cbn [raw_axiom] in Hax.
  apply guard_some in Hax as [Hwf Hq]. subst q. rewrite eap_hfinite_formula_language in Hwf.
  cbn [formula_wf] in Hwf. apply andb_true_iff in Hwf as [Hp _].
  apply eap_vacuous_axiom_correct. exists p. auto.
Qed.
Lemma eap_instantiate_from_accepted rho p t q tc cc :
  term_denote rho tc = word_code (tree_bits (enc_axiom (LInstantiate p t))) ->
  term_denote rho cc = word_code (tree_bits (enc_formula q)) ->
  axiom_formula THFinite (LInstantiate p t) = Some q ->
  formula_denote rho (eap_instantiate_axiom_formula tc cc).
Proof.
  intros Htc Hcc Hax. unfold axiom_formula in Hax. cbn [raw_axiom] in Hax.
  apply guard_some in Hax as [Hwf Hq]. subst q. rewrite eap_hfinite_formula_language in Hwf.
  cbn [formula_wf] in Hwf. apply andb_true_iff in Hwf as [Hp Hs].
  apply eap_instantiate_axiom_correct. exists p, t. auto.
Qed.

Definition eap_quantifier_axiom_formula tag claim :=
  Or (eap_vacuous_axiom_formula tag claim) (eap_instantiate_axiom_formula tag claim).
Definition eap_quantifier_tag tag := match tag with LVacuous _ | LInstantiate _ _ => true | _ => false end.
Lemma eap_quantifier_axiom_bounded tag claim : bounded (eap_quantifier_axiom_formula tag claim).
Proof. apply B_Imp; [apply B_Not, eap_vacuous_axiom_bounded |apply eap_instantiate_axiom_bounded]. Qed.

Theorem eap_quantifier_axiom_correct rho tc cc :
  formula_denote rho (eap_quantifier_axiom_formula tc cc) <->
  exists tag p, eap_quantifier_tag tag = true /\
    term_denote rho tc = word_code (tree_bits (enc_axiom tag)) /\
    term_denote rho cc = word_code (tree_bits (enc_formula p)) /\
    axiom_formula THFinite tag = Some p.
Proof.
  unfold eap_quantifier_axiom_formula. rewrite eap_disjunction_denote by
    (apply bounded_formula_denote_dec, eap_vacuous_axiom_bounded).
  split.
  - intros [H|H].
    + apply eap_vacuous_axiom_correct in H as (p & Hp & Htc & Hcc).
      exists (LVacuous p), (Imp p (All (ren S p))). repeat split; auto using eap_vacuous_accepted.
    + apply eap_instantiate_axiom_correct in H as (p & t & Hp & Hs & Htc & Hcc).
      exists (LInstantiate p t), (Imp (All p) (subst0 t p)). repeat split; auto using eap_instantiate_accepted.
  - intros (tag & p & Htag & Htc & Hcc & Hax). destruct tag; try discriminate.
    + left. eapply eap_vacuous_from_accepted; eassumption.
    + right. eapply eap_instantiate_from_accepted; eassumption.
Qed.

Example eap_vacuous_axiom_template_delta0 : delta0b TEA (eap_vacuous_axiom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Example eap_instantiate_axiom_template_delta0 : delta0b TEA (eap_instantiate_axiom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Example eap_quantifier_axiom_template_delta0 : delta0b TEA (eap_quantifier_axiom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Example eap_quantifier_axiom_template_scoped : scoped 2 (eap_quantifier_axiom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.

Print Assumptions eap_vacuous_axiom_correct.
Print Assumptions eap_instantiate_axiom_correct.
Print Assumptions eap_quantifier_axiom_correct.
Print Assumptions eap_quantifier_axiom_template_delta0.
Print Assumptions eap_quantifier_axiom_template_scoped.
