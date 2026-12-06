(** Exact bounded graph of the frozen H separation schema.  Both renamings
    are literal capture-avoiding syntax operations; the body may be open. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics TraceFormulas EAProofSyntaxPatterns
  EAProofSyntaxH EAProofSyntaxHCorrect EAProofSyntaxHConstructors
  EAProofSyntaxTransformConstructors EAProofSyntaxTransformFormula
  EAProofSyntaxTransformFormulaCorrect EAProofSyntaxTransformTermInstances
  EAProofSyntaxTransformRenaming EAProofPredicateHilbertBindings
  EAProofPredicateDirectAxioms EAProofPredicateNumeral EAProofPredicateBinaryHAxioms.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_sep_tag_pattern := eap_pat_tag 16 (EAPFork (EAPCode 0) (EAPCode 1)).
Definition eap_sep_claim_pattern := eap_pat_ex (eap_pat_all
  (eap_pat_iff (eap_pat_mem (EAPFixed (enc_term (Var 0))) (EAPFixed (enc_term (Var 1))))
    (eap_pat_and (eap_pat_mem (EAPFixed (enc_term (Var 0))) (EAPCode 2)) (EAPCode 3)))).
Definition eap_sep_trees a p := eap_four (enc_term a) (enc_formula p)
  (enc_term (ren_term (fun i => S (S i)) a)) (enc_formula (ren (up_ren S) p)).

Lemma eap_sep_tag_tree a p : eap_pattern_tree (eap_sep_trees a p) (fun _ => 0%nat)
  eap_sep_tag_pattern = enc_axiom (HSep a p).
Proof. reflexivity. Qed.
Lemma eap_sep_claim_tree a p : eap_pattern_tree (eap_sep_trees a p) (fun _ => 0%nat)
  eap_sep_claim_pattern = enc_formula (separation_formula a p).
Proof. reflexivity. Qed.

Lemma eap_double_shift_term_given rho source output a :
  term_denote rho source = eapt_termcode a ->
  (formula_denote rho (eapt_lift_term_formula (succ one) source output) <->
    term_denote rho output = eapt_termcode (ren_term (fun i => S (S i)) a)).
Proof.
  intro Ha. rewrite eap_lift_term_given by exact Ha.
  cbn [term_denote succ one zero arithmetic_fn1 N.to_nat]. reflexivity.
Qed.
Lemma eap_ren_under_given rho source output p :
  term_denote rho source = eapt_formcode p ->
  (formula_denote rho (eapt_ren_formula one source output) <->
    formula_wf TH p = true /\ term_denote rho output = eapt_formcode (ren (up_ren S) p)).
Proof.
  intro Hp. rewrite eapt_ren_formula_under_shift. split.
  - intros (q & Hq & Hcq & Hout).
    assert (q=p) by (apply eapt_formcode_injective; congruence). now subst.
  - intros [W H]. exists p. auto.
Qed.

Definition eap_sep_matrix tag claim av pv ar pr :=
  And (eap_h_term_graph av)
    (And (eapt_ren_formula one pv pr)
      (And (eapt_lift_term_formula (succ one) av ar)
        (And (eap_pattern_formula eap_sep_tag_pattern (eap_four av pv ar pr) (fun _ => zero) tag)
          (eap_pattern_formula eap_sep_claim_pattern (eap_four av pv ar pr) (fun _ => zero) claim)))).
Definition eap_sep_axiom_formula tag claim := eph_exists 4 (add tag claim)
  (eap_sep_matrix (eph_lift 4 tag) (eph_lift 4 claim) (Var 3) (Var 2) (Var 1) (Var 0)).

Lemma eap_ren_formula_bounded cutoff source output : bounded (eapt_ren_formula cutoff source output).
Proof. apply eapt_formula_graph_bounded, eapt_rename_variable_bounded. Qed.
Local Ltac eap_sep_bound := repeat first
  [apply eap_h_diagram_bounded | apply eap_ren_formula_bounded | apply eap_lift_term_bounded
    | apply eap_pattern_bounded | apply arithmetic_bounded_and].
Lemma eap_sep_matrix_bounded tag claim a p ar pr : bounded (eap_sep_matrix tag claim a p ar pr).
Proof. unfold eap_sep_matrix. eap_sep_bound. Qed.
Lemma eap_sep_axiom_bounded tag claim : bounded (eap_sep_axiom_formula tag claim).
Proof. apply eph_exists_bounded, eap_sep_matrix_bounded. Qed.

Lemma eap_sep_matrix_denote rho tag claim av pv ar pr :
  formula_denote rho (eap_sep_matrix tag claim av pv ar pr) <->
  exists a p, term_wf TH a = true /\ formula_wf TH p = true /\
    term_denote rho av = eapt_termcode a /\ term_denote rho pv = eapt_formcode p /\
    term_denote rho ar = eapt_termcode (ren_term (fun i => S (S i)) a) /\
    term_denote rho pr = eapt_formcode (ren (up_ren S) p) /\
    term_denote rho tag = word_code (tree_bits (enc_axiom (HSep a p))) /\
    term_denote rho claim = word_code (tree_bits (enc_formula (separation_formula a p))).
Proof.
  unfold eap_sep_matrix. do 4 (rewrite conjunction_denote by
    (apply bounded_formula_denote_dec; eap_sep_bound)).
  rewrite eap_h_term_correct, eapt_ren_formula_under_shift. split.
  - intros [[a [Ha Hca]] [[p [Hp [Hcp Hcpr]]] [Har [Htag Hclaim]]]].
    rewrite eap_double_shift_term_given in Har by exact Hca.
    assert (HC : forall i, term_denote rho (eap_four av pv ar pr i) =
      word_code (tree_bits (eap_sep_trees a p i))).
    { intros [|[|[|i]]]; assumption. }
    apply (proj1 (@eap_pattern_correct rho eap_sep_tag_pattern (eap_four av pv ar pr)
      (fun _ => zero) (eap_sep_trees a p) (fun _ => 0%nat) tag HC ltac:(reflexivity))) in Htag.
    apply (proj1 (@eap_pattern_correct rho eap_sep_claim_pattern (eap_four av pv ar pr)
      (fun _ => zero) (eap_sep_trees a p) (fun _ => 0%nat) claim HC ltac:(reflexivity))) in Hclaim.
    rewrite eap_sep_tag_tree in Htag. rewrite eap_sep_claim_tree in Hclaim.
    exists a, p. auto 10.
  - intros (a & p & Ha & Hp & Hca & Hcp & Har & Hpr & Htag & Hclaim).
    split; [exists a; auto |]. split; [exists p; auto |]. split.
    + now apply eap_double_shift_term_given with a.
    + assert (HC : forall i, term_denote rho (eap_four av pv ar pr i) =
        word_code (tree_bits (eap_sep_trees a p i))).
      { intros [|[|[|i]]]; assumption. }
      split.
      * apply (proj2 (@eap_pattern_correct rho eap_sep_tag_pattern (eap_four av pv ar pr)
          (fun _ => zero) (eap_sep_trees a p) (fun _ => 0%nat) tag HC ltac:(reflexivity))).
        now rewrite eap_sep_tag_tree.
      * apply (proj2 (@eap_pattern_correct rho eap_sep_claim_pattern (eap_four av pv ar pr)
          (fun _ => zero) (eap_sep_trees a p) (fun _ => 0%nat) claim HC ltac:(reflexivity))).
        now rewrite eap_sep_claim_tree.
Qed.

Lemma eap_sep_field_bounds a p :
  eapt_termcode a <= word_code (tree_bits (enc_axiom (HSep a p))) /\
  eapt_formcode p <= word_code (tree_bits (enc_axiom (HSep a p))) /\
  eapt_termcode (ren_term (fun i => S (S i)) a) <= word_code (tree_bits (enc_formula (separation_formula a p))) /\
  eapt_formcode (ren (up_ren S) p) <= word_code (tree_bits (enc_formula (separation_formula a p))).
Proof.
  repeat split; apply eap_subtree_bound;
    cbn [enc_axiom separation_formula Iff And Or Ex mem enc_formula];
    eauto 20 using EAPSubSelf, EAPSubLeft, EAPSubRight.
Qed.

Theorem eap_sep_axiom_correct rho tag claim :
  formula_denote rho (eap_sep_axiom_formula tag claim) <->
  exists a p, term_wf TH a = true /\ formula_wf TH p = true /\
    term_denote rho tag = word_code (tree_bits (enc_axiom (HSep a p))) /\
    term_denote rho claim = word_code (tree_bits (enc_formula (separation_formula a p))).
Proof.
  unfold eap_sep_axiom_formula. rewrite eph_exists_denote by apply eap_sep_matrix_bounded.
  cbn [eph_witnesses]. setoid_rewrite eap_sep_matrix_denote.
  cbn [term_denote eph_lift extend_valuation add arithmetic_fn2]. repeat setoid_rewrite term_denote_lift.
  split.
  - intros (av & Hav & pv & Hpv & ar & Har & pr & Hpr & a & p & Ha & Hp & Hca & Hcp & Hcar & Hcpr & Htag & Hclaim).
    exists a, p. auto.
  - intros (a & p & Ha & Hp & Htag & Hclaim).
    destruct (eap_sep_field_bounds a p) as (Ba & Bp & Bar & Bpr).
    rewrite <- Htag in Ba, Bp. rewrite <- Hclaim in Bar, Bpr.
    exists (eapt_termcode a). split; [lia |]. exists (eapt_formcode p). split; [lia |].
    exists (eapt_termcode (ren_term (fun i => S (S i)) a)). split; [lia |].
    exists (eapt_formcode (ren (up_ren S) p)). split; [lia |].
    exists a, p. auto 10.
Qed.

Lemma eap_sep_accepted a p : term_wf TH a = true -> formula_wf TH p = true ->
  axiom_formula THFinite (HSep a p) = Some (separation_formula a p).
Proof.
  intros Ha Hp. unfold axiom_formula.
  change (guard (formula_wf THFinite (separation_formula a p)) (separation_formula a p) = Some (separation_formula a p)).
  rewrite eap_hfinite_formula_language. unfold separation_formula, Iff, And, Or, Ex, mem.
  cbn [formula_wf term_wf rel2_ok Nat.eqb]. rewrite !term_wf_ren, !formula_wf_ren, Ha, Hp. reflexivity.
Qed.

Example eap_sep_axiom_template_delta0 : delta0b TEA (eap_sep_axiom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Example eap_sep_axiom_template_scoped : scoped 2 (eap_sep_axiom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Print Assumptions eap_sep_axiom_correct.
Print Assumptions eap_sep_accepted.
Print Assumptions eap_sep_axiom_template_delta0.
Print Assumptions eap_sep_axiom_template_scoped.
