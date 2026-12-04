(** The exact S and 2S domains. Their arithmetic relation and the explicit
    coded-trace downward theorem are proved natively in arbitrary EA models. *)
From Hw Require Import SuperexponentialCut EAInterpretation EARelationalSemantics
  EASumSemantics SumAtomicArithmetic SumRelationalTransfer
  EANativeCutSum EACodedTraceLaws EACodedTraceSuppliers.
Unset Implicit Arguments.

Theorem eas_superexp_downward M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) : sum_downward M (eas_domain M superexp_cut_template).
Proof.
  exact (eanc_superexp_downward_from_validity M classic HM
    (eac_downward_valid (eac_actual_coded_trace_laws classic) M HM)).
Qed.

Theorem eas_double_superexp_contains_pairs M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) :
  sum_rel_contains_pairs M (eas_domain M double_superexp_cut_template)
    (eas_domain M superexp_cut_template).
Proof.
  apply (eanc_double_cut_contains_pairs_from_downward M classic HM).
  exact (eas_superexp_downward M classic HM).
Qed.

Print Assumptions eas_superexp_downward.
Print Assumptions eas_double_superexp_contains_pairs.
