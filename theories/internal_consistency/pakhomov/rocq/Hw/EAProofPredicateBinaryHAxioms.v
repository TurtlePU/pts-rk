(** Exact Extensionality and hierarchy axiom clauses.  Captured term shifts
    are checked by the literal raw-term lifting graph. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics TraceFormulas EAProofSyntaxPatterns
  EAProofSyntaxH EAProofSyntaxHCorrect EAProofSyntaxHConstructors
  EAProofSyntaxTransformConstructors EAProofSyntaxTransformTerm EAProofSyntaxTransformTermCorrect
  EAProofSyntaxTransformTermInstances EAProofPredicateHilbertBindings
  EAProofPredicateDirectAxioms EAProofPredicateNumeral.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_four {X : Type} (a b c d : X) i :=
  match i with O => a | S O => b | S (S O) => c | _ => d end.
Inductive eap_binary_h_kind := EAP_Ext | EAP_Hierarchy.
Definition eap_binary_h_tag k a b := match k with EAP_Ext => HExt a b | EAP_Hierarchy => HV a b end.
Definition eap_binary_h_claim k a b :=
  match k with EAP_Ext => extensionality_formula a b | EAP_Hierarchy => hierarchy_formula a b end.
Definition eap_binary_h_shift k b :=
  match k with EAP_Ext => ren_term S b | EAP_Hierarchy => ren_term S (ren_term S b) end.
Definition eap_binary_h_amount k := match k with EAP_Ext => one | EAP_Hierarchy => succ one end.
Definition eap_binary_h_tag_pattern k := eap_pat_tag
  (match k with EAP_Ext => 15%nat | EAP_Hierarchy => 17%nat end) (EAPFork (EAPCode 0) (EAPCode 1)).
Definition eap_binary_h_claim_pattern k := match k with
  | EAP_Ext => eap_pat_iff (eap_pat_eq (EAPCode 0) (EAPCode 1))
      (eap_pat_all (eap_pat_iff
        (eap_pat_mem (EAPFixed (enc_term (Var 0))) (EAPCode 2))
        (eap_pat_mem (EAPFixed (enc_term (Var 0))) (EAPCode 3))))
  | EAP_Hierarchy => eap_pat_iff (eap_pat_mem (EAPCode 1) (eap_pat_vh (EAPCode 0)))
      (eap_pat_ex (eap_pat_and
        (eap_pat_mem (EAPFixed (enc_term (Var 0))) (EAPCode 2))
        (eap_pat_all (eap_pat_imp
          (eap_pat_mem (EAPFixed (enc_term (Var 0))) (EAPCode 3))
          (eap_pat_mem (EAPFixed (enc_term (Var 0))) (EAPFixed (enc_term (vh (Var 1))))))))) end.

Lemma eap_binary_h_tag_tree k a b :
  eap_pattern_tree (fun i => enc_term (eap_four a b (ren_term S a) (eap_binary_h_shift k b) i))
    (fun _ => 0%nat) (eap_binary_h_tag_pattern k) = enc_axiom (eap_binary_h_tag k a b).
Proof. destruct k; reflexivity. Qed.
Lemma eap_binary_h_claim_tree k a b :
  eap_pattern_tree (fun i => enc_term (eap_four a b (ren_term S a) (eap_binary_h_shift k b) i))
    (fun _ => 0%nat) (eap_binary_h_claim_pattern k) = enc_formula (eap_binary_h_claim k a b).
Proof. destruct k; reflexivity. Qed.

Lemma eap_lift_term_given rho amount source output t : term_denote rho source = eapt_termcode t ->
  (formula_denote rho (eapt_lift_term_formula amount source output) <->
   term_denote rho output = eapt_termcode (ren_term (fun i => N.to_nat (term_denote rho amount)+i)%nat t)).
Proof.
  intro Ht. rewrite eapt_lift_term_correct. split.
  - intros (u & Hu & Ho). assert (u=t) by (apply eapt_termcode_injective; congruence). now subst.
  - intro Ho. exists t. auto.
Qed.
Lemma eap_binary_h_shift_given rho k source output t : term_denote rho source = eapt_termcode t ->
  (formula_denote rho (eapt_lift_term_formula (eap_binary_h_amount k) source output) <->
   term_denote rho output = eapt_termcode (eap_binary_h_shift k t)).
Proof.
  intro Ht. rewrite eap_lift_term_given by exact Ht. destruct k; cbn [eap_binary_h_amount eap_binary_h_shift
    term_denote succ one zero arithmetic_fn1 N.to_nat]; [reflexivity |].
  now rewrite ren_term_comp.
Qed.
Lemma eap_shift_term_given rho source output t : term_denote rho source = eapt_termcode t ->
  (formula_denote rho (eapt_lift_term_formula one source output) <->
   term_denote rho output = eapt_termcode (ren_term S t)).
Proof. apply (@eap_binary_h_shift_given rho EAP_Ext source output t). Qed.

Definition eap_binary_h_matrix k tag claim a b ar br :=
  And (eap_h_term_graph a) (And (eap_h_term_graph b)
    (And (eapt_lift_term_formula one a ar)
      (And (eapt_lift_term_formula (eap_binary_h_amount k) b br)
        (And (eap_pattern_formula (eap_binary_h_tag_pattern k) (eap_four a b ar br) (fun _ => zero) tag)
          (eap_pattern_formula (eap_binary_h_claim_pattern k) (eap_four a b ar br) (fun _ => zero) claim))))).
Definition eap_binary_h_axiom_formula k tag claim := eph_exists 4 (add tag claim)
  (eap_binary_h_matrix k (eph_lift 4 tag) (eph_lift 4 claim) (Var 3) (Var 2) (Var 1) (Var 0)).

Lemma eap_lift_term_bounded amount source output : bounded (eapt_lift_term_formula amount source output).
Proof. apply eapt_term_graph_bounded, eapt_lift_variable_bounded. Qed.
Local Ltac eap_binary_h_bound := repeat first
  [apply eap_h_diagram_bounded | apply eap_lift_term_bounded | apply eap_pattern_bounded | apply arithmetic_bounded_and].
Lemma eap_binary_h_matrix_bounded k tag claim a b ar br : bounded (eap_binary_h_matrix k tag claim a b ar br).
Proof. unfold eap_binary_h_matrix. eap_binary_h_bound. Qed.
Lemma eap_binary_h_axiom_bounded k tag claim : bounded (eap_binary_h_axiom_formula k tag claim).
Proof. apply eph_exists_bounded, eap_binary_h_matrix_bounded. Qed.

Lemma eap_binary_h_matrix_denote rho k tag claim av bv ar br :
  formula_denote rho (eap_binary_h_matrix k tag claim av bv ar br) <->
  exists a b, term_wf TH a = true /\ term_wf TH b = true /\
    term_denote rho av = eapt_termcode a /\ term_denote rho bv = eapt_termcode b /\
    term_denote rho ar = eapt_termcode (ren_term S a) /\
    term_denote rho br = eapt_termcode (eap_binary_h_shift k b) /\
    term_denote rho tag = word_code (tree_bits (enc_axiom (eap_binary_h_tag k a b))) /\
    term_denote rho claim = word_code (tree_bits (enc_formula (eap_binary_h_claim k a b))).
Proof.
  unfold eap_binary_h_matrix. do 5 (rewrite conjunction_denote by
    (apply bounded_formula_denote_dec; eap_binary_h_bound)).
  rewrite !eap_h_term_correct. split.
  - intros [[a [Ha Hca]] [[b [Hb Hcb]] [Har [Hbr [Htag Hclaim]]]]].
    rewrite eap_shift_term_given in Har by exact Hca.
    rewrite eap_binary_h_shift_given in Hbr by exact Hcb.
    assert (HC : forall i, term_denote rho (eap_four av bv ar br i) =
      word_code (tree_bits (enc_term (eap_four a b (ren_term S a) (eap_binary_h_shift k b) i)))).
    { intros [|[|[|i]]]; assumption. }
    apply (proj1 (@eap_pattern_correct rho (eap_binary_h_tag_pattern k) (eap_four av bv ar br)
      (fun _ => zero) (fun i => enc_term (eap_four a b (ren_term S a) (eap_binary_h_shift k b) i))
      (fun _ => 0%nat) tag HC ltac:(reflexivity))) in Htag.
    apply (proj1 (@eap_pattern_correct rho (eap_binary_h_claim_pattern k) (eap_four av bv ar br)
      (fun _ => zero) (fun i => enc_term (eap_four a b (ren_term S a) (eap_binary_h_shift k b) i))
      (fun _ => 0%nat) claim HC ltac:(reflexivity))) in Hclaim.
    rewrite eap_binary_h_tag_tree in Htag. rewrite eap_binary_h_claim_tree in Hclaim.
    exists a, b. auto 10.
  - intros (a & b & Ha & Hb & Hca & Hcb & Har & Hbr & Htag & Hclaim).
    split; [exists a; auto |]. split; [exists b; auto |]. split.
    + now apply eap_shift_term_given with a.
    + split; [now apply eap_binary_h_shift_given with b |].
      assert (HC : forall i, term_denote rho (eap_four av bv ar br i) =
        word_code (tree_bits (enc_term (eap_four a b (ren_term S a) (eap_binary_h_shift k b) i)))).
      { intros [|[|[|i]]]; assumption. }
      split.
      * apply (proj2 (@eap_pattern_correct rho (eap_binary_h_tag_pattern k) (eap_four av bv ar br)
          (fun _ => zero) (fun i => enc_term (eap_four a b (ren_term S a) (eap_binary_h_shift k b) i))
          (fun _ => 0%nat) tag HC ltac:(reflexivity))). now rewrite eap_binary_h_tag_tree.
      * apply (proj2 (@eap_pattern_correct rho (eap_binary_h_claim_pattern k) (eap_four av bv ar br)
          (fun _ => zero) (fun i => enc_term (eap_four a b (ren_term S a) (eap_binary_h_shift k b) i))
          (fun _ => 0%nat) claim HC ltac:(reflexivity))). now rewrite eap_binary_h_claim_tree.
Qed.

Lemma eap_binary_h_field_bounds k a b :
  eapt_termcode a <= word_code (tree_bits (enc_axiom (eap_binary_h_tag k a b))) /\
  eapt_termcode b <= word_code (tree_bits (enc_axiom (eap_binary_h_tag k a b))) /\
  eapt_termcode (ren_term S a) <= word_code (tree_bits (enc_formula (eap_binary_h_claim k a b))) /\
  eapt_termcode (eap_binary_h_shift k b) <= word_code (tree_bits (enc_formula (eap_binary_h_claim k a b))).
Proof.
  destruct k; repeat split; apply eap_subtree_bound;
    cbn [eap_binary_h_tag eap_binary_h_claim eap_binary_h_shift enc_axiom extensionality_formula hierarchy_formula
      Iff And Or Ex subset mem vh enc_formula ren_term];
    eauto 20 using EAPSubSelf, EAPSubLeft, EAPSubRight.
Qed.

Theorem eap_binary_h_axiom_correct rho k tag claim :
  formula_denote rho (eap_binary_h_axiom_formula k tag claim) <->
  exists a b, term_wf TH a = true /\ term_wf TH b = true /\
    term_denote rho tag = word_code (tree_bits (enc_axiom (eap_binary_h_tag k a b))) /\
    term_denote rho claim = word_code (tree_bits (enc_formula (eap_binary_h_claim k a b))).
Proof.
  unfold eap_binary_h_axiom_formula. rewrite eph_exists_denote by apply eap_binary_h_matrix_bounded.
  cbn [eph_witnesses]. setoid_rewrite eap_binary_h_matrix_denote.
  cbn [term_denote eph_lift extend_valuation add arithmetic_fn2]. repeat setoid_rewrite term_denote_lift.
  split.
  - intros (av & Hav & bv & Hbv & ar & Har & br & Hbr & a & b & Ha & Hb & Hca & Hcb & Hcar & Hcbr & Htag & Hclaim).
    exists a, b. auto.
  - intros (a & b & Ha & Hb & Htag & Hclaim).
    destruct (eap_binary_h_field_bounds k a b) as (Ba & Bb & Bar & Bbr).
    rewrite <- Htag in Ba, Bb. rewrite <- Hclaim in Bar, Bbr.
    exists (eapt_termcode a). split; [lia |]. exists (eapt_termcode b). split; [lia |].
    exists (eapt_termcode (ren_term S a)). split; [lia |].
    exists (eapt_termcode (eap_binary_h_shift k b)). split; [lia |].
    exists a, b. auto 10.
Qed.

Lemma eap_binary_h_accepted k a b : term_wf TH a = true -> term_wf TH b = true ->
  axiom_formula THFinite (eap_binary_h_tag k a b) = Some (eap_binary_h_claim k a b).
Proof.
  intros Ha Hb. unfold axiom_formula.
  assert (Hr : raw_axiom THFinite (eap_binary_h_tag k a b) = Some (eap_binary_h_claim k a b))
    by (destruct k; reflexivity).
  rewrite Hr, eap_hfinite_formula_language. destruct k;
    unfold eap_binary_h_claim, extensionality_formula, hierarchy_formula,
      subset, Iff, And, Or, Ex, mem, vh;
    cbn [formula_wf term_wf fn1_ok rel2_ok Nat.eqb]; rewrite !term_wf_ren, Ha, Hb; reflexivity.
Qed.

Example eap_hext_axiom_template_delta0 : delta0b TEA (eap_binary_h_axiom_formula EAP_Ext (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Example eap_hierarchy_axiom_template_delta0 : delta0b TEA (eap_binary_h_axiom_formula EAP_Hierarchy (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Example eap_binary_h_axiom_template_scoped k : scoped 2 (eap_binary_h_axiom_formula k (Var 0) (Var 1)) = true.
Proof. destruct k; reflexivity. Qed.
Print Assumptions eap_binary_h_axiom_correct.
Print Assumptions eap_binary_h_accepted.
Print Assumptions eap_hext_axiom_template_delta0.
Print Assumptions eap_hierarchy_axiom_template_delta0.
