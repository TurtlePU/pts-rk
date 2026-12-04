(** Literal direct-axiom graphs preserve H typing on arbitrary native
    codes.  The finite context witness block is interpreted without decoding. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EAProofSyntaxPatterns EAProofSyntaxH EAProofPredicateHilbertBindings
  EAProofPredicateAxiomContexts EAProofPredicateDirectAxioms EAProofNativeAxiomBindings
  EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping EAProofNativeContextPatterns.
Unset Implicit Arguments.

Section Axioms.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eac_context_native X enc wf (ctx : @eap_axiom_context X enc wf) term_root
    rho tag claim a c z :
  er_term_denote M rho tag a -> er_term_denote M rho claim c -> er_zero M z ->
  er_formula_denote M rho (eap_context_formula ctx (eap_h_diagram_formula term_root) tag claim) ->
  exists fields, (forall i, eas_h_typed M term_root (fields i)) /\
    eas_pattern_values M (eac_tag_pattern ctx) fields (fun _ => z) a /\
    eas_pattern_values M (eac_claim_pattern ctx) fields (fun _ => z) c.
Proof.
  intros Ha Hc Hz H. destruct (er_term_total M A rho (add tag claim)) as [cap Hcap].
  unfold eap_context_formula in H. rewrite (ehn_exists_block M classic HM (eac_count ctx)
    rho (add tag claim) cap _ Hcap) in H.
  destruct H as [values [_ H]]. unfold eap_context_matrix in H.
  rewrite !(er_and_denote M classic) in H. destruct H as [Hfields [Htag Hclaim]].
  pose (tau := ehn_block_env M (eac_count ctx) values rho).
  fold tau in Hfields, Htag, Hclaim.
  rewrite (ehn_fields_denote M classic HM tau (eac_count ctx)
    (eap_h_diagram_formula term_root) (eas_h_typed M term_root)
    (fun tau t v Hv => eas_h_typed_denote M classic HM tau term_root t v Hv)) in Hfields.
  pose (fields := fun i => values (eap_slot (eac_count ctx) i)).
  assert (Hvalues : forall i, er_term_denote M tau (Var (eap_slot (eac_count ctx) i)) (fields i)).
  { intro i. cbn [er_term_denote]. unfold tau, fields. rewrite ehn_block_local by
      (apply eap_slot_bound, eac_count_positive). apply er_eq_refl, A. }
  exists fields. split.
  - intro i. specialize (Hfields (eap_slot (eac_count ctx) i)
      (eap_slot_bound i (eac_count_positive ctx))).
    unfold tau in Hfields. rewrite ehn_block_local in Hfields by (apply eap_slot_bound, eac_count_positive).
    exact Hfields.
  - split.
    + apply (proj1 (eas_pattern_values_denote M classic HM tau (eac_tag_pattern ctx)
        (fun i => Var (eap_slot (eac_count ctx) i)) (fun _ => zero) fields (fun _ => z)
        (eph_lift (eac_count ctx) tag) a Hvalues ltac:(intro; exact Hz)
        (proj2 (ehn_block_lift M HM rho (eac_count ctx) values tag a) Ha))), Htag.
    + apply (proj1 (eas_pattern_values_denote M classic HM tau (eac_claim_pattern ctx)
        (fun i => Var (eap_slot (eac_count ctx) i)) (fun _ => zero) fields (fun _ => z)
        (eph_lift (eac_count ctx) claim) c Hvalues ltac:(intro; exact Hz)
        (proj2 (ehn_block_lift M HM rho (eac_count ctx) values claim c) Hc))), Hclaim.
Qed.

Theorem eac_context_claim_typed X enc wf (ctx : @eap_axiom_context X enc wf) term_root rho tag claim c :
  eac_h_pattern (fun _ => term_root) false (eac_claim_pattern ctx) ->
  er_term_denote M rho claim c ->
  er_formula_denote M rho (eap_context_formula ctx (eap_h_diagram_formula term_root) tag claim) ->
  eas_h_typed M false c.
Proof.
  intros Hpattern Hc H. destruct (er_term_total M A rho tag) as [a Ha]. destruct (er_zero_total M A) as [z Hz].
  destruct (eac_context_native X enc wf ctx term_root rho tag claim a c z Ha Hc Hz H)
    as [fields [Hfields [_ Hclaim]]].
  exact (eac_pattern_typed M classic HM (fun _ => term_root) false _ Hpattern fields (fun _ => z) c Hfields Hclaim).
Qed.

Theorem eac_prop_axiom_typed rho k tag claim c : er_term_denote M rho claim c ->
  er_formula_denote M rho (eap_prop_axiom_formula k tag claim) -> eas_h_typed M false c.
Proof.
  intros Hc H. apply (eac_context_claim_typed _ _ _ (eap_prop_context k) false rho tag claim c);
    [exact (eac_prop_claim_typed k)|exact Hc|exact H].
Qed.
Theorem eac_term_axiom_typed rho k tag claim c : er_term_denote M rho claim c ->
  er_formula_denote M rho (eap_term_axiom_formula k tag claim) -> eas_h_typed M false c.
Proof.
  intros Hc H. apply (eac_context_claim_typed _ _ _ (eap_term_context k) true rho tag claim c);
    [exact (eac_term_claim_typed k)|exact Hc|exact H].
Qed.
Theorem eac_direct_axiom_typed rho tag claim c : er_term_denote M rho claim c ->
  er_formula_denote M rho (eap_direct_axiom_formula tag claim) -> eas_h_typed M false c.
Proof.
  intros Hc H. unfold eap_direct_axiom_formula in H. rewrite !(er_or_denote M classic) in H.
  destruct H as [H|[H|[H|[H|[H|[H|[H|H]]]]]]];
    first [eapply eac_prop_axiom_typed; eassumption | eapply eac_term_axiom_typed; eassumption].
Qed.

End Axioms.
Print Assumptions eac_context_native.
Print Assumptions eac_direct_axiom_typed.
