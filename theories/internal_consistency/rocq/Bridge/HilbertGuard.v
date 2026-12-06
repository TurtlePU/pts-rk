(** Exact free-variable Hilbert interface for HWFormulaAlignment.consistency_alignment. *)
From Stdlib Require Import Lia.
From Hw Require Import Syntax Hilbert Theories TheoryHilbertContext EAHilbertDelta0
  EAModelCompleteness EARelationalSemantics EAInterpretation.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticDoubleTowerDomain.
From PTSHw Require Import HWArithmetic.
From Bridge Require Import ProjectToHw.

Definition local_guard := encode (ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0).
Definition incoming_guard := double_superexp_cut_template.

Lemma open_guard_by_completeness (classic : forall P : Prop, ~~P -> P) p :
  formula_wf TEA p = true -> scoped 1 p = true ->
  (forall M, er_model M -> forall rho, er_formula_denote M rho p) -> Provable TEA p.
Proof.
  intros wf sc valid.
  assert (closed_proof : Provable TEA (All p)).
  { apply (@ea_model_semantic_completeness classic); [exact wf|exact sc|].
    intros M HM rho a. exact (valid M HM (er_extend M a rho)). }
  assert (inst : subst0 (Var 0) p = p).
  { unfold subst0. transitivity (subst Var p); [|apply subst_id].
    apply (subst_ext_scoped 1); [intros [|i] hi; [reflexivity|lia]|exact sc]. }
  rewrite <- inst at 1. apply theory_context_empty_provable.
  apply theory_context_all_elim; [apply TC_theorem; exact closed_proof|reflexivity].
Qed.

Theorem D_implies_doubleS (classic : forall P : Prop, ~~P -> P) :
  Provable TEA (Imp local_guard incoming_guard).
Proof.
  apply (open_guard_by_completeness classic); [reflexivity|reflexivity|].
  intros M HM rho. exact (D_to_doubleS M classic HM rho).
Qed.

Theorem doubleS_implies_D (classic : forall P : Prop, ~~P -> P) :
  Provable TEA (Imp incoming_guard local_guard).
Proof.
  apply (open_guard_by_completeness classic); [reflexivity|reflexivity|].
  intros M HM rho. exact (EncodedGuard.doubleS_to_D M classic HM rho).
Qed.

Theorem hilbert_guard_equivalence (classic : forall P : Prop, ~~P -> P) :
  eamm_equivalent local_guard incoming_guard.
Proof. split; [apply D_implies_doubleS|apply doubleS_implies_D]; exact classic. Qed.

Print Assumptions D_implies_doubleS.
Print Assumptions doubleS_implies_D.
Print Assumptions hilbert_guard_equivalence.
