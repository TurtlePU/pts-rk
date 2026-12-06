(** Direct source-side specialization of both published forward calls.
    The two tower derivations inhabit the original EA Hilbert calculus. *)
From Hw Require Import Theories Syntax Hilbert EAInterpretation SuperexponentialCut HOrdinalSuperexponential.
From Hw.generated Require EAMM0TowerProofs.
From Pi1Limits Require RelativeCardSourcePrefix.
Unset Implicit Arguments.

Definition tower_certificates : hse_tower_certificates.
Proof.
 constructor.
 - exact EAMM0TowerProofs.eamm_ea_deep_tower_zero.
 - exact (@EAMM0TowerProofs.eamm_ea_deep_tower_successor (Var 0)(Var 1) eq_refl eq_refl).
Qed.
Theorem single phi (accepted:pi1_pred_sentenceb phi=true) :
 Provable TEA (ea_superexp_translation phi) -> RelativeCardSourcePrefix.conclusion false phi.
Proof. exact (RelativeCardSourcePrefix.accepted tower_certificates false phi accepted). Qed.
Theorem double phi (accepted:pi1_pred_sentenceb phi=true) :
 Provable TEA (ea_double_superexp_translation phi) -> RelativeCardSourcePrefix.conclusion true phi.
Proof. exact (RelativeCardSourcePrefix.accepted tower_certificates true phi accepted). Qed.
Print Assumptions single.
Print Assumptions double.
