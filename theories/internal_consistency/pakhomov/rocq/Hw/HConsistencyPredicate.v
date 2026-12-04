(** The exact, specialized THFinite consistency interface.  PrfCntH is the
    literal arithmetic acceptance predicate for the frozen v1 contradiction
    packets.  ConPredH has a literal universal prefix and bounded TPred
    matrix.  This file proves its meaning and guards, not internal soundness. *)
From Stdlib Require Import NArith.NArith Bool.Bool.
From Hw Require Import Syntax Hilbert Theories ProofCode ArithmeticSemantics
  EAProofPredicateAxioms EAProofPredicateAxiomGuards EAProofPredicatePacket
  EAProofPredicateHilbertGuards EAPredicateNormalization
  EAPredicateBoundedDeltaSyntax EAPredicateBoundedDeltaSemantics
  EARelationalSemantics SumRelationalSemantics EASumSemantics
  EAInterpretation FullNATInterpretation EACutConsistencyAssembly.
Unset Implicit Arguments.

Definition PrfCntH : formula := eph_counterproof_formula eap_axiom_formula (Var 0).
Definition PrfCntPredH : formula := epb_delta_existential 1 PrfCntH.
Definition ConPredH : formula := epb_delta_negative 1 PrfCntH.
Definition ConPredH_EA : formula := ea_double_superexp_translation ConPredH.
Definition ConPredH_H : formula := full_nat_translation 0 ConPredH.

Theorem PrfCntH_exact rho : formula_denote rho PrfCntH <->
  check_h_contradiction_code (rho 0%nat) = true.
Proof. exact (eph_counterproof_correct eap_axiom_formula eap_axiom_bounded eap_axiom_correct rho (Var 0)). Qed.

Theorem PrfCntH_delta0 : delta0b TEA PrfCntH = true.
Proof.
  apply delta0b_correct. split.
  - apply eph_counterproof_language; [exact eap_axiom_language|reflexivity].
  - apply eph_counterproof_bounded, eap_axiom_bounded.
Qed.
Theorem PrfCntH_scoped : scoped 1 PrfCntH = true.
Proof. apply eph_counterproof_scoped; [exact eap_axiom_scoped|reflexivity]. Qed.

Theorem PrfCntPredH_normalize_checked : epb_normalize_delta0 1 PrfCntH = Some PrfCntPredH.
Proof. unfold epb_normalize_delta0. now rewrite PrfCntH_delta0, PrfCntH_scoped. Qed.
Theorem ConPredH_guard : pi1_pred_sentenceb ConPredH = true.
Proof. exact (eca_consistency_guard PrfCntH PrfCntH_delta0 PrfCntH_scoped). Qed.
Theorem ConPredH_EA_language : formula_wf TEA ConPredH_EA = true.
Proof. exact (eca_source_language PrfCntH PrfCntH_delta0 PrfCntH_scoped). Qed.
Theorem ConPredH_EA_closed : closed ConPredH_EA = true.
Proof. exact (eca_source_closed PrfCntH PrfCntH_delta0 PrfCntH_scoped). Qed.

Section Models.
Context (M : ea_rel_structure) (classic : sum_classical) (HM : er_model M).

Theorem PrfCntPredH_full_denote rho :
  sum_rel_denote M (fun _ => True) rho PrfCntPredH <-> er_formula_denote M rho PrfCntH.
Proof. exact (epb_delta_existential_denote M classic HM 1 PrfCntH rho PrfCntH_delta0 PrfCntH_scoped). Qed.
Theorem PrfCntPredH_cut_sound rho x : eas_domain M double_superexp_cut_template x ->
  sum_rel_denote M (eas_domain M double_superexp_cut_template) (er_extend M x rho) PrfCntPredH ->
  er_formula_denote M (er_extend M x rho) PrfCntH.
Proof. exact (eca_positive_cut_sound M classic HM PrfCntH rho x PrfCntH_delta0 PrfCntH_scoped). Qed.
Theorem ConPredH_full_denote rho :
  sum_rel_denote M (fun _ => True) rho ConPredH <->
  forall code, ~er_formula_denote M (er_extend M code rho) PrfCntH.
Proof. exact (epb_delta_negative_denote M classic HM 1 PrfCntH rho PrfCntH_delta0 PrfCntH_scoped). Qed.

End Models.

(** This is the exact outstanding finite-model soundness premise.  Naming
    the proposition does not supply it as an assumption or theorem. *)
Definition PrfCntH_cut_rejection : Prop := forall M, er_model M -> forall code rho,
  eas_domain M double_superexp_cut_template code ->
    ~er_formula_denote M (er_extend M code rho) PrfCntH.

Theorem ConPredH_EA_from_cut_rejection (classic : sum_classical) :
  PrfCntH_cut_rejection -> Provable TEA ConPredH_EA.
Proof. exact (eca_source_provable classic PrfCntH PrfCntH_delta0 PrfCntH_scoped). Qed.
Theorem ConPredH_H_from_cut_rejection (classic : sum_classical) :
  PrfCntH_cut_rejection -> Provable TH ConPredH_H.
Proof. exact (eca_target_provable classic PrfCntH PrfCntH_delta0 PrfCntH_scoped). Qed.

Print Assumptions PrfCntH_exact.
Print Assumptions PrfCntH_delta0.
Print Assumptions PrfCntH_scoped.
Print Assumptions ConPredH_guard.
Print Assumptions PrfCntPredH_cut_sound.
Print Assumptions ConPredH_EA_from_cut_rejection.
Print Assumptions ConPredH_H_from_cut_rejection.
