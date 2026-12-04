From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.SelfConsistency Require ExplicitBinaryProofs NativeProofCodes.
From Interpretation_of_R Require DirectRStructural.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Interpretation_of_R.functional Require DirectRFirstOrder.
From Hw Require Hilbert.
From RankFragmentTarget Require Instance.
From FiniteReflection Require Inference Specialize Trace Witness.
Module B := ExplicitBinaryProofs.ExplicitBinaryProofs.
Module N := NativeProofCodes.NativeProofCodes.

Theorem trace_exact p :
  (exists w, Trace.accepts p w) <-> B.proof_of_bottom p = true.
Proof. exact (Trace.C.A_exact (Trace.E.extend p (fun _=>0))). Qed.

Definition attack classic p w (accept : Trace.accepts p w) :=
  proj1_sig (DirectRTheorem7.Theorem7.effective_deduction _
    (@Witness.counterinstance classic p w accept)).

Theorem application classic p w (accept : Trace.accepts p w) :
  @typ nat RankSorts 0 ε
    (app (@attack classic p w accept) (proj1_sig (Witness.witness classic)))
    N.Bottom.
Proof.
 apply (DirectRStructural.Structural.arrow_application ε _ _ (Witness.classifier classic) N.Bottom).
 - exact (proj2_sig (DirectRTheorem7.Theorem7.effective_deduction _
       (@Witness.counterinstance classic p w accept))).
 - exact (proj2_sig (Witness.witness classic)).
Qed.
Print Assumptions trace_exact.
Print Assumptions application.

Definition level_type classic k :=
  DirectRFirstOrder.FirstOrder.sentence_translation
    (Specialize.instance_at k (Witness.leaves classic) Trace.target).

Definition evaluate classic k :=
  DirectRTheorem7.Theorem7.effective_deduction _
    (Specialize.instantiate k (Witness.leaves classic) Trace.target
      (proj1 (Inference.certified _ _ (Hilbert.certificate_ok (Instance.source classic))))).

Theorem at_level classic k :
  @typ nat RankSorts 0 ε
    (app (proj1_sig (evaluate classic k)) (proj1_sig (Witness.witness classic)))
    (level_type classic k).
Proof.
 apply (DirectRStructural.Structural.arrow_application ε _ _ (Witness.classifier classic)
    (level_type classic k)).
 - exact (proj2_sig (evaluate classic k)).
 - exact (proj2_sig (Witness.witness classic)).
Qed.
Print Assumptions at_level.
