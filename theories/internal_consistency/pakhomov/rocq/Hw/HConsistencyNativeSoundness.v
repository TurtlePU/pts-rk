(** The precise remaining interface between coded finite-model truth and
    the frozen counterproof predicate.  The chronological induction and
    packet plumbing are proved; the finite truth witness is still a premise. *)
From Hw Require Import Syntax Hilbert Theories SyntaxCodec ProofCode ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeCodingSyntax
  EAProofSyntaxPatterns EAProofPredicateHilbertSyntax EAProofPredicatePacket
  EAProofPredicateAxioms EAProofNativeHilbertBindings EAProofNativeHilbertRules
  EAProofNativeHilbertArrays EAInterpretation EASumSemantics HConsistencyPredicate.
Unset Implicit Arguments.

Record hcn_finite_truth (M : ea_rel_structure) (cap : er_carrier M) : Type := {
  hcn_valid_claim : er_carrier M -> Prop;
  hcn_valid_definable : ean_bounded_definable M hcn_valid_claim;
  hcn_valid_rules : ehn_rule_laws M cap hcn_valid_claim eap_axiom_formula;
  hcn_contradiction_false : forall rho c,
    er_term_denote M rho (eap_literal (eph_code (enc_formula contradiction))) c ->
    ~hcn_valid_claim c
}.

Theorem hcn_counterproof_rejected M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) code (truth : hcn_finite_truth M code) rho :
  ~er_formula_denote M (er_extend M code rho) PrfCntH.
Proof.
  pose (A := er_model_algebra M HM). intro H. unfold PrfCntH, eph_counterproof_formula in H.
  apply (proj1 (enc_bounded_exists_denote M classic A (er_extend M code rho)
    (Var 0) _ code ltac:(ehn_eval A))) in H.
  destruct H as [root [Hroot H]]. apply (er_and_denote M classic) in H as [_ H].
  pose (tau := er_extend M root (er_extend M code rho)). fold tau in H.
  destruct (er_term_total M A tau (eap_literal (eph_code (enc_formula contradiction)))) as [c Hc].
  apply (hcn_contradiction_false M code truth tau c Hc).
  exact (ehn_proof_sound M classic HM code (hcn_valid_claim M code truth) eap_axiom_formula
    (hcn_valid_definable M code truth) (hcn_valid_rules M code truth) tau
    (ren_term S (Var 0)) (Var 0) (eap_literal (eph_code (enc_formula contradiction))) c
    ltac:(unfold tau; ehn_eval A) Hc H).
Qed.

(** Nonemptiness is in Prop: constructing the model-indexed witness does not
    require choosing a global function from models to witnesses. *)
Definition hcn_truth_on_double_cut : Prop := forall M, er_model M -> forall code,
  eas_domain M double_superexp_cut_template code -> inhabited (hcn_finite_truth M code).

Theorem hcn_cut_rejection (classic : forall P : Prop, ~~P -> P) :
  hcn_truth_on_double_cut -> PrfCntH_cut_rejection.
Proof.
  intros H M HM code rho Hcode. destruct (H M HM code Hcode) as [truth].
  exact (hcn_counterproof_rejected M classic HM code truth rho).
Qed.
Theorem hcn_EA_consistency (classic : forall P : Prop, ~~P -> P) :
  hcn_truth_on_double_cut -> Provable TEA ConPredH_EA.
Proof. intro H. apply (ConPredH_EA_from_cut_rejection classic), (hcn_cut_rejection classic H). Qed.
Theorem hcn_H_consistency (classic : forall P : Prop, ~~P -> P) :
  hcn_truth_on_double_cut -> Provable TH ConPredH_H.
Proof. intro H. apply (ConPredH_H_from_cut_rejection classic), (hcn_cut_rejection classic H). Qed.

Print Assumptions hcn_counterproof_rejected.
Print Assumptions hcn_cut_rejection.
Print Assumptions hcn_EA_consistency.
Print Assumptions hcn_H_consistency.
