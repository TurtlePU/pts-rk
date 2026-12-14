(** SUM agreement and finite-margin removal for the fixed H arithmetic
    graphs. The only proof inputs are their original recurrence certificates. *)
From Hw Require Import Syntax Hilbert Theories EAInterpretation FullNATInterpretation
  HSetSemantics HSetoidSemantics HSetoidFacts HFullNatGraphLaws HFullNatStructure
  HFullNatSumLaws HFullNatMultiplicationLaws HFullNatExponentLaws
  HFullNatSubpairs HFullNatAtomicBridge HSumTransfer
  SumInterpretation SumRelationalTransfer SumAtomicAgreement.
Unset Implicit Arguments.

Theorem hfs_natural_atomic_agreement M (classic : h_classical) (HM : hs_model M)
    (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws)
    (exp_cert : hfg_exp_laws) : hst_natural_atomic_agreement M.
Proof.
  apply (hfs_atomic_bridge M classic HM). intros anchor Hanchor.
  exact (sum_rel_atomic_agreement (hfs_natural_structure M anchor Hanchor)
    (hfs_basic_laws M classic HM add_cert mul_cert exp_cert anchor Hanchor)
    (hfs_add_laws M classic HM add_cert anchor Hanchor)
    (hfs_multiplication_laws M classic HM add_cert mul_cert anchor Hanchor)
    (hfs_exponent_laws M classic HM add_cert exp_cert anchor Hanchor)
    (hfs_halving_law M classic HM add_cert anchor Hanchor) classic
    (fun _ => True) (fun _ => True) (fun _ _ _ _ => I)).
Qed.

Theorem hfs_finite_margin_removal (classic : h_classical)
    (add_cert : hfg_add_laws) (mul_cert : hfg_mul_laws)
    (exp_cert : hfg_exp_laws) n phi :
  pi1_pred_sentenceb phi = true ->
  Provable TEA (ea_double_superexp_translation phi) ->
  Provable TH (full_nat_translation n (sum_translation phi)) ->
  Provable TH (full_nat_translation 0 phi).
Proof.
  exact (hst_finite_margin_removal classic add_cert mul_cert exp_cert
    (fun M HM => hfs_subpair_laws M classic HM add_cert)
    (fun M HM => hfs_natural_atomic_agreement M classic HM add_cert mul_cert exp_cert)
    n phi).
Qed.

Print Assumptions hfs_natural_atomic_agreement.
Print Assumptions hfs_finite_margin_removal.
