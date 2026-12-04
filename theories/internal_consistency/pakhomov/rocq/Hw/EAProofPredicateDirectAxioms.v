(** Exact bounded clauses for the frozen logical axioms without syntax
    transformations.  This is a component of the full THFinite axiom graph. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics TraceFormulas EAProofSyntaxAtoms EAProofSyntaxPatterns EAProofSyntaxH
  EAProofSyntaxHCorrect EAProofSyntaxHConstructors EAProofPredicateAxiomContexts.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_pat_tag n p := EAPFork (EAPFixed (Atom n)) p.
Definition eap_pat_eq p q := eap_pat_tag 0 (EAPFork p q).
Definition eap_pat_imp p q := eap_pat_tag 4 (EAPFork p q).
Definition eap_pat_not p := eap_pat_tag 5 p.
Definition eap_pat_all p := eap_pat_tag 6 p.
Definition eap_pat_and p q := eap_pat_not (eap_pat_imp p (eap_pat_not q)).
Definition eap_pat_iff p q := eap_pat_and (eap_pat_imp p q) (eap_pat_imp q p).
Definition eap_pat_vh p := eap_pat_tag 2 (EAPFork (EAPFixed (Atom 0)) p).
Definition eap_pat_mem p q := eap_pat_tag 2 (EAPFork (EAPFixed (Atom 0)) (EAPFork p q)).

Inductive eap_prop_axiom_kind := EAP_K | EAP_S | EAP_C | EAP_AllDist.
Definition eap_prop_count k := match k with EAP_S => 3%nat | _ => 2%nat end.
Definition eap_prop_tag k (f : nat -> formula) := match k with
  | EAP_K => LK (f 0%nat) (f 1%nat)
  | EAP_S => LS (f 0%nat) (f 1%nat) (f 2%nat)
  | EAP_C => LC (f 0%nat) (f 1%nat)
  | EAP_AllDist => LAllDist (f 0%nat) (f 1%nat) end.
Definition eap_prop_claim k (f : nat -> formula) := match k with
  | EAP_K => Imp (f 0%nat) (Imp (f 1%nat) (f 0%nat))
  | EAP_S => Imp (Imp (f 0%nat) (Imp (f 1%nat) (f 2%nat)))
      (Imp (Imp (f 0%nat) (f 1%nat)) (Imp (f 0%nat) (f 2%nat)))
  | EAP_C => Imp (Imp (Not (f 0%nat)) (Not (f 1%nat))) (Imp (f 1%nat) (f 0%nat))
  | EAP_AllDist => Imp (All (Imp (f 0%nat) (f 1%nat))) (Imp (All (f 0%nat)) (All (f 1%nat))) end.
Definition eap_prop_tag_pattern k := match k with
  | EAP_K => eap_pat_tag 0 (EAPFork (EAPCode 0) (EAPCode 1))
  | EAP_S => eap_pat_tag 1 (EAPFork (EAPCode 0) (EAPFork (EAPCode 1) (EAPCode 2)))
  | EAP_C => eap_pat_tag 2 (EAPFork (EAPCode 0) (EAPCode 1))
  | EAP_AllDist => eap_pat_tag 3 (EAPFork (EAPCode 0) (EAPCode 1)) end.
Definition eap_prop_claim_pattern k := match k with
  | EAP_K => eap_pat_imp (EAPCode 0) (eap_pat_imp (EAPCode 1) (EAPCode 0))
  | EAP_S => eap_pat_imp (eap_pat_imp (EAPCode 0) (eap_pat_imp (EAPCode 1) (EAPCode 2)))
      (eap_pat_imp (eap_pat_imp (EAPCode 0) (EAPCode 1)) (eap_pat_imp (EAPCode 0) (EAPCode 2)))
  | EAP_C => eap_pat_imp (eap_pat_imp (eap_pat_not (EAPCode 0)) (eap_pat_not (EAPCode 1)))
      (eap_pat_imp (EAPCode 1) (EAPCode 0))
  | EAP_AllDist => eap_pat_imp (eap_pat_all (eap_pat_imp (EAPCode 0) (EAPCode 1)))
      (eap_pat_imp (eap_pat_all (EAPCode 0)) (eap_pat_all (EAPCode 1))) end.

Lemma eap_hfinite_term_language t : term_wf THFinite t = term_wf TH t.
Proof. induction t; cbn; congruence. Qed.
Lemma eap_hfinite_formula_language p : formula_wf THFinite p = formula_wf TH p.
Proof. induction p; cbn; now rewrite ?eap_hfinite_term_language, ?IHp, ?IHp1, ?IHp2. Qed.

Definition eap_prop_context (k : eap_prop_axiom_kind) : @eap_axiom_context formula enc_formula (formula_wf TH).
Proof.
  refine {| eac_count := eap_prop_count k;
    eac_tag_pattern := eap_prop_tag_pattern k; eac_claim_pattern := eap_prop_claim_pattern k;
    eac_tag := eap_prop_tag k; eac_claim := eap_prop_claim k |}.
  - destruct k; cbn; lia.
  - destruct k; reflexivity.
  - destruct k; reflexivity.
  - destruct k; reflexivity.
  - destruct k; reflexivity.
  - intros f Hwf. destruct k; unfold axiom_formula; cbn [eap_prop_tag eap_prop_claim raw_axiom];
      rewrite eap_hfinite_formula_language; cbn [formula_wf]; rewrite !Hwf; reflexivity.
  - destruct k; intros f i Hi; cbn [eap_prop_count] in Hi;
      destruct i as [|[|[|i]]]; try lia; apply eap_subtree_bound;
      cbn [eap_prop_tag enc_axiom]; eauto 6 using EAPSubSelf, EAPSubLeft, EAPSubRight.
Defined.

Inductive eap_term_axiom_kind := EAP_EqRefl | EAP_EqEuclid | EAP_Fn1 | EAP_Rel2.
Definition eap_term_count k := match k with
  | EAP_EqRefl => 1%nat | EAP_EqEuclid => 3%nat | EAP_Fn1 => 2%nat | EAP_Rel2 => 4%nat end.
Definition eap_term_tag k (f : nat -> term) := match k with
  | EAP_EqRefl => LEqRefl (f 0%nat)
  | EAP_EqEuclid => LEqEuclid (f 0%nat) (f 1%nat) (f 2%nat)
  | EAP_Fn1 => LFn1 0 (f 0%nat) (f 1%nat)
  | EAP_Rel2 => LRel2 0 (f 0%nat) (f 1%nat) (f 2%nat) (f 3%nat) end.
Definition eap_term_claim k (f : nat -> term) := match k with
  | EAP_EqRefl => Eq (f 0%nat) (f 0%nat)
  | EAP_EqEuclid => Imp (Eq (f 0%nat) (f 1%nat))
      (Imp (Eq (f 0%nat) (f 2%nat)) (Eq (f 1%nat) (f 2%nat)))
  | EAP_Fn1 => Imp (Eq (f 0%nat) (f 1%nat)) (Eq (vh (f 0%nat)) (vh (f 1%nat)))
  | EAP_Rel2 => Imp (Eq (f 0%nat) (f 1%nat))
      (Imp (Eq (f 2%nat) (f 3%nat)) (Iff (mem (f 0%nat) (f 2%nat)) (mem (f 1%nat) (f 3%nat)))) end.
Definition eap_term_tag_pattern k := match k with
  | EAP_EqRefl => eap_pat_tag 6 (EAPCode 0)
  | EAP_EqEuclid => eap_pat_tag 7 (EAPFork (EAPCode 0) (EAPFork (EAPCode 1) (EAPCode 2)))
  | EAP_Fn1 => eap_pat_tag 8 (EAPFork (EAPFixed (Atom 0)) (EAPFork (EAPCode 0) (EAPCode 1)))
  | EAP_Rel2 => eap_pat_tag 11 (EAPFork (EAPFixed (Atom 0))
      (EAPFork (EAPCode 0) (EAPFork (EAPCode 1) (EAPFork (EAPCode 2) (EAPCode 3))))) end.
Definition eap_term_claim_pattern k := match k with
  | EAP_EqRefl => eap_pat_eq (EAPCode 0) (EAPCode 0)
  | EAP_EqEuclid => eap_pat_imp (eap_pat_eq (EAPCode 0) (EAPCode 1))
      (eap_pat_imp (eap_pat_eq (EAPCode 0) (EAPCode 2)) (eap_pat_eq (EAPCode 1) (EAPCode 2)))
  | EAP_Fn1 => eap_pat_imp (eap_pat_eq (EAPCode 0) (EAPCode 1))
      (eap_pat_eq (eap_pat_vh (EAPCode 0)) (eap_pat_vh (EAPCode 1)))
  | EAP_Rel2 => eap_pat_imp (eap_pat_eq (EAPCode 0) (EAPCode 1))
      (eap_pat_imp (eap_pat_eq (EAPCode 2) (EAPCode 3))
        (eap_pat_iff (eap_pat_mem (EAPCode 0) (EAPCode 2)) (eap_pat_mem (EAPCode 1) (EAPCode 3)))) end.

Definition eap_term_context (k : eap_term_axiom_kind) : @eap_axiom_context term enc_term (term_wf TH).
Proof.
  refine {| eac_count := eap_term_count k;
    eac_tag_pattern := eap_term_tag_pattern k; eac_claim_pattern := eap_term_claim_pattern k;
    eac_tag := eap_term_tag k; eac_claim := eap_term_claim k |}.
  - destruct k; cbn; lia.
  - destruct k; reflexivity.
  - destruct k; reflexivity.
  - destruct k; reflexivity.
  - destruct k; reflexivity.
  - intros f Hwf. destruct k; unfold axiom_formula; cbn [eap_term_tag eap_term_claim raw_axiom];
      rewrite eap_hfinite_formula_language; unfold Iff, And, mem, vh;
      cbn [formula_wf term_wf fn1_ok rel2_ok Nat.eqb]; rewrite !Hwf; reflexivity.
  - destruct k; intros f i Hi; cbn [eap_term_count] in Hi;
      destruct i as [|[|[|[|i]]]]; try lia; apply eap_subtree_bound;
      cbn [eap_term_tag enc_axiom]; eauto 8 using EAPSubSelf, EAPSubLeft, EAPSubRight.
Defined.

Definition eap_prop_axiom_formula k := eap_context_formula (eap_prop_context k) eap_h_formula_graph.
Definition eap_term_axiom_formula k := eap_context_formula (eap_term_context k) eap_h_term_graph.
Lemma eap_prop_axiom_correct rho k a c :
  formula_denote rho (eap_prop_axiom_formula k a c) <->
  exists f, (forall i, formula_wf TH (f i) = true) /\
    term_denote rho a = word_code (tree_bits (enc_axiom (eap_prop_tag k f))) /\
    term_denote rho c = word_code (tree_bits (enc_formula (eap_prop_claim k f))).
Proof.
  apply (@eap_context_correct formula enc_formula (formula_wf TH) (Eq (Var 0) (Var 0))
    (eap_prop_context k) eap_h_formula_graph rho a c).
  - apply eap_h_diagram_bounded.
  - apply eap_h_formula_correct.
Qed.
Lemma eap_term_axiom_correct rho k a c :
  formula_denote rho (eap_term_axiom_formula k a c) <->
  exists f, (forall i, term_wf TH (f i) = true) /\
    term_denote rho a = word_code (tree_bits (enc_axiom (eap_term_tag k f))) /\
    term_denote rho c = word_code (tree_bits (enc_formula (eap_term_claim k f))).
Proof.
  apply (@eap_context_correct term enc_term (term_wf TH) (Var 0)
    (eap_term_context k) eap_h_term_graph rho a c).
  - apply eap_h_diagram_bounded.
  - apply eap_h_term_correct.
Qed.

Definition eap_direct_axiom_formula a c :=
  Or (eap_prop_axiom_formula EAP_K a c)
    (Or (eap_prop_axiom_formula EAP_S a c)
      (Or (eap_prop_axiom_formula EAP_C a c)
        (Or (eap_prop_axiom_formula EAP_AllDist a c)
          (Or (eap_term_axiom_formula EAP_EqRefl a c)
            (Or (eap_term_axiom_formula EAP_EqEuclid a c)
              (Or (eap_term_axiom_formula EAP_Fn1 a c)
                (eap_term_axiom_formula EAP_Rel2 a c))))))).
Lemma eap_prop_axiom_bounded k a c : bounded (eap_prop_axiom_formula k a c).
Proof. apply eap_context_bounded, eap_h_diagram_bounded. Qed.
Lemma eap_term_axiom_bounded k a c : bounded (eap_term_axiom_formula k a c).
Proof. apply eap_context_bounded, eap_h_diagram_bounded. Qed.
Lemma eap_direct_axiom_bounded a c : bounded (eap_direct_axiom_formula a c).
Proof. unfold eap_direct_axiom_formula, Or. repeat first
  [apply eap_prop_axiom_bounded | apply eap_term_axiom_bounded | apply B_Imp | apply B_Not]. Qed.

Example eap_direct_axiom_template_delta0 : delta0b TEA (eap_direct_axiom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Example eap_direct_axiom_template_scoped : scoped 2 (eap_direct_axiom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Print Assumptions eap_prop_context.
Print Assumptions eap_term_context.
Print Assumptions eap_prop_axiom_correct.
Print Assumptions eap_term_axiom_correct.
Print Assumptions eap_direct_axiom_template_delta0.
Print Assumptions eap_direct_axiom_template_scoped.

Definition eap_direct_tag (a : axiom_tag) : bool := match a with
  | LK _ _ | LS _ _ _ | LC _ _ | LAllDist _ _ | LEqRefl _ | LEqEuclid _ _ _
  | LFn1 0 _ _ | LRel2 0 _ _ _ _ => true | _ => false end.

Lemma eap_prop_fields_wf k f : formula_wf TH (eap_prop_claim k f) = true ->
  forall i, (i < eap_prop_count k)%nat -> formula_wf TH (f i) = true.
Proof.
  destruct k; cbn [eap_prop_claim formula_wf eap_prop_count];
    repeat rewrite andb_true_iff; intros H i Hi; destruct i as [|[|[|i]]]; try lia; tauto.
Qed.
Lemma eap_term_fields_wf k f : formula_wf TH (eap_term_claim k f) = true ->
  forall i, (i < eap_term_count k)%nat -> term_wf TH (f i) = true.
Proof.
  destruct k; unfold eap_term_claim, Iff, And, mem, vh;
    cbn [formula_wf term_wf fn1_ok rel2_ok eap_term_count Nat.eqb];
    repeat rewrite andb_true_iff; intros H i Hi; destruct i as [|[|[|[|i]]]]; try lia; tauto.
Qed.
Lemma eap_prop_from_accepted rho k f p tc cc :
  term_denote rho tc = word_code (tree_bits (enc_axiom (eap_prop_tag k f))) ->
  term_denote rho cc = word_code (tree_bits (enc_formula p)) ->
  axiom_formula THFinite (eap_prop_tag k f) = Some p ->
  formula_denote rho (eap_prop_axiom_formula k tc cc).
Proof.
  intros Htc Hcc Hax. unfold axiom_formula in Hax.
  assert (Hr : raw_axiom THFinite (eap_prop_tag k f) = Some (eap_prop_claim k f)) by (destruct k; reflexivity).
  rewrite Hr in Hax. apply guard_some in Hax as [Hwf Hp]. subst p.
  rewrite eap_hfinite_formula_language in Hwf.
  apply eap_prop_axiom_correct. exists (fun i => f (eap_slot (eap_prop_count k) i)). split.
  - intro i. eapply eap_prop_fields_wf; [exact Hwf |]. apply eap_slot_bound. destruct k; cbn; lia.
  - split.
    + pose proof (eac_tag_slots (eap_prop_context k) f) as Hslots.
      change (eap_prop_tag k (fun i => f (eap_slot (eap_prop_count k) i)) = eap_prop_tag k f) in Hslots.
      now rewrite Hslots.
    + pose proof (eac_claim_slots (eap_prop_context k) f) as Hslots.
      change (eap_prop_claim k (fun i => f (eap_slot (eap_prop_count k) i)) = eap_prop_claim k f) in Hslots.
      now rewrite Hslots.
Qed.
Lemma eap_term_from_accepted rho k f p tc cc :
  term_denote rho tc = word_code (tree_bits (enc_axiom (eap_term_tag k f))) ->
  term_denote rho cc = word_code (tree_bits (enc_formula p)) ->
  axiom_formula THFinite (eap_term_tag k f) = Some p ->
  formula_denote rho (eap_term_axiom_formula k tc cc).
Proof.
  intros Htc Hcc Hax. unfold axiom_formula in Hax.
  assert (Hr : raw_axiom THFinite (eap_term_tag k f) = Some (eap_term_claim k f)) by (destruct k; reflexivity).
  rewrite Hr in Hax. apply guard_some in Hax as [Hwf Hp]. subst p.
  rewrite eap_hfinite_formula_language in Hwf.
  apply eap_term_axiom_correct. exists (fun i => f (eap_slot (eap_term_count k) i)). split.
  - intro i. eapply eap_term_fields_wf; [exact Hwf |]. apply eap_slot_bound. destruct k; cbn; lia.
  - split.
    + pose proof (eac_tag_slots (eap_term_context k) f) as Hslots.
      change (eap_term_tag k (fun i => f (eap_slot (eap_term_count k) i)) = eap_term_tag k f) in Hslots.
      now rewrite Hslots.
    + pose proof (eac_claim_slots (eap_term_context k) f) as Hslots.
      change (eap_term_claim k (fun i => f (eap_slot (eap_term_count k) i)) = eap_term_claim k f) in Hslots.
      now rewrite Hslots.
Qed.

Theorem eap_direct_axiom_sound rho tc cc :
  formula_denote rho (eap_direct_axiom_formula tc cc) ->
  exists tag p, eap_direct_tag tag = true /\
    term_denote rho tc = word_code (tree_bits (enc_axiom tag)) /\
    term_denote rho cc = word_code (tree_bits (enc_formula p)) /\
    axiom_formula THFinite tag = Some p.
Proof.
  assert (HP : forall k, formula_denote rho (eap_prop_axiom_formula k tc cc) ->
    exists tag p, eap_direct_tag tag = true /\
      term_denote rho tc = word_code (tree_bits (enc_axiom tag)) /\
      term_denote rho cc = word_code (tree_bits (enc_formula p)) /\
      axiom_formula THFinite tag = Some p).
  { intros k H. apply eap_prop_axiom_correct in H as (f & Hwf & Htc & Hcc).
    exists (eap_prop_tag k f), (eap_prop_claim k f). split; [destruct k; reflexivity |].
    split; [exact Htc |]. split; [exact Hcc |]. exact (eac_accepted (eap_prop_context k) f Hwf). }
  assert (HT : forall k, formula_denote rho (eap_term_axiom_formula k tc cc) ->
    exists tag p, eap_direct_tag tag = true /\
      term_denote rho tc = word_code (tree_bits (enc_axiom tag)) /\
      term_denote rho cc = word_code (tree_bits (enc_formula p)) /\
      axiom_formula THFinite tag = Some p).
  { intros k H. apply eap_term_axiom_correct in H as (f & Hwf & Htc & Hcc).
    exists (eap_term_tag k f), (eap_term_claim k f). split; [destruct k; reflexivity |].
    split; [exact Htc |]. split; [exact Hcc |]. exact (eac_accepted (eap_term_context k) f Hwf). }
  unfold eap_direct_axiom_formula. repeat rewrite eap_disjunction_denote by
    (apply bounded_formula_denote_dec; first [apply eap_prop_axiom_bounded | apply eap_term_axiom_bounded]).
  intros [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; eauto.
Qed.

Print Assumptions eap_direct_axiom_sound.

Lemma eap_direct_tag_context tag : eap_direct_tag tag = true ->
  (exists k f, tag = eap_prop_tag k f) \/ (exists k f, tag = eap_term_tag k f).
Proof.
  destruct tag as [p q|p q r|p q|p q|p|p t|a|a b c|f a b|f a b c d|
    r a b|r a b c d|r a b c d e f|i a b|p|a b|a p|a b|n];
    intro H; cbn [eap_direct_tag] in H; try discriminate.
  - left. exists EAP_K, (fun i => match i with O => p | _ => q end). reflexivity.
  - left. exists EAP_S, (fun i => match i with O => p | S O => q | _ => r end). reflexivity.
  - left. exists EAP_C, (fun i => match i with O => p | _ => q end). reflexivity.
  - left. exists EAP_AllDist, (fun i => match i with O => p | _ => q end). reflexivity.
  - right. exists EAP_EqRefl, (fun _ => a). reflexivity.
  - right. exists EAP_EqEuclid, (fun i => match i with O => a | S O => b | _ => c end). reflexivity.
  - destruct f; [|discriminate]. right.
    exists EAP_Fn1, (fun i => match i with O => a | _ => b end). reflexivity.
  - destruct r; [|discriminate]. right.
    exists EAP_Rel2, (fun i => match i with O => a | S O => b | S (S O) => c | _ => d end).
    reflexivity.
Qed.

Theorem eap_direct_axiom_complete rho tc cc tag p :
  eap_direct_tag tag = true ->
  term_denote rho tc = word_code (tree_bits (enc_axiom tag)) ->
  term_denote rho cc = word_code (tree_bits (enc_formula p)) ->
  axiom_formula THFinite tag = Some p -> formula_denote rho (eap_direct_axiom_formula tc cc).
Proof.
  intros Hdirect Htc Hcc Hax. unfold eap_direct_axiom_formula.
  repeat rewrite eap_disjunction_denote by (apply bounded_formula_denote_dec;
    first [apply eap_prop_axiom_bounded | apply eap_term_axiom_bounded]).
  destruct (eap_direct_tag_context tag Hdirect) as [(k & f & Htag) | (k & f & Htag)]; subst tag.
  - pose proof (@eap_prop_from_accepted rho k f p tc cc Htc Hcc Hax) as H.
    destruct k; tauto.
  - pose proof (@eap_term_from_accepted rho k f p tc cc Htc Hcc Hax) as H.
    destruct k; tauto.
Qed.

Theorem eap_direct_axiom_correct rho tc cc :
  formula_denote rho (eap_direct_axiom_formula tc cc) <->
  exists tag p, eap_direct_tag tag = true /\
    term_denote rho tc = word_code (tree_bits (enc_axiom tag)) /\
    term_denote rho cc = word_code (tree_bits (enc_formula p)) /\
    axiom_formula THFinite tag = Some p.
Proof.
  split; [apply eap_direct_axiom_sound |]. intros (tag & p & Hdirect & Htc & Hcc & Hax).
  eapply eap_direct_axiom_complete; eassumption.
Qed.

Print Assumptions eap_direct_axiom_correct.
