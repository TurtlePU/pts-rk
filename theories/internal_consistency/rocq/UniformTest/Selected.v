(** Tests at the literal object-R selector, applied to two fixed numeral
    representations. The PTS classifier uses exactly the R conclusion. *)
From Stdlib Require Import List.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Hw Require Hilbert Theories.
From Uniform Require Selector.
From UniformLogic Require Branch Replay.
From UniformTest Require Admission Diagram Endpoint Ordinal Separation Threshold.
Import ListNotations FirstOrder FunctionalSyntax.

Definition test_scheme :=
  Branch.mix Selector.finite_branch (Ordinal.interpretation false) (Ordinal.interpretation true).
Definition classifier p := Branch.translate test_scheme (@Diagram.origin 0) p.

Theorem replay_numeral i : derives [] (classifier (Admission.admitted i)).
Proof.
  eapply (Replay.checked (Theories.axiom_formula Theories.THFinite) Selector.finite_branch
    (Ordinal.interpretation false) (Ordinal.interpretation true)
    (Hilbert.ax_certificate (Theories.HNumeral i) (Admission.admitted i)) _ 0 Diagram.origin [] (Admission.numeral_checked i));
    apply Ordinal.admits.
Qed.

Definition numeral_term i : Endpoint.witness (classifier (Admission.admitted i)) :=
  DirectRTheorem7.Theorem7.effective_deduction _ (replay_numeral i).

Theorem replay_separation : derives [] (classifier Separation.claim).
Proof. apply Separation.replay. Qed.

Definition separation_term : Endpoint.witness (classifier Separation.claim) :=
  DirectRTheorem7.Theorem7.effective_deduction _ replay_separation.

Theorem distinguishes_every_level k :
  derives [] (classifier (Admission.admitted (S k))) /\
  derives [] (neg (Branch.translate (Diagram.finite k) (@Diagram.origin 0) (Admission.admitted (S k)))).
Proof. split; [apply replay_numeral|apply Threshold.above; apply PeanoNat.Nat.lt_succ_diag_r]. Qed.

Print Assumptions replay_numeral.
Print Assumptions numeral_term.
Print Assumptions replay_separation.
Print Assumptions separation_term.
Print Assumptions distinguishes_every_level.
