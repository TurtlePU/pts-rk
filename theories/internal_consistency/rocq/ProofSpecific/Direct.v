(** Pass the actual EA derivation to the bundle's conservation theorem before
    either of the reference numerical certificate searches. *)
From Hw Require Hilbert Theories CertifiedForwardTranslation.
From PTSHw Require HWFormulaC HWFormulaAlignment HWDeduction.
From Bridge Require HilbertGuard.
From ManuscriptStepTwo Require Endpoint.
From ProofSpecific Require Target.

Definition deduction (classic : forall P : Prop, ~~ P -> P) :
    Theories.Provable Theories.TH Target.target :=
  CertifiedForwardTranslation.ea_h_double_superexp_conservation classic
    HWFormulaC.encoded_C HWFormulaC.encoded_C_guard
    (Hilbert.D_MP (proj1 (HWFormulaAlignment.consistency_alignment
       (HilbertGuard.hilbert_guard_equivalence classic)))
       (HWDeduction.closed_proof _ Endpoint.consistency)).

Print Assumptions deduction.
