From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Hw Require Hilbert Theories CertifiedProofSearch.
From Robinson Require Import FiniteFold.
From Robinson Require ModelDiagram.
From RankFragmentTarget Require Instance.
From FiniteReflection Require Reading Inference Diagram Specialize Trace.
Import FirstOrder FunctionalSyntax ListNotations.

Definition leaves classic :=
  Inference.conditions (Hilbert.certificate (Instance.source classic)).
Definition sentence classic := Reading.close (leaves classic) Trace.target.
Definition classifier classic := sentence_translation (sentence classic).

Theorem deduction classic : @derives 0 [] (sentence classic).
Proof.
 exact (Inference.theoremhood _ _ (Hilbert.certificate_ok (Instance.source classic))).
Qed.

Definition witness classic :
  {t : Term nat 0 | @typ nat RankSorts 0 ε t (classifier classic)} :=
  DirectRTheorem7.Theorem7.effective_deduction _ (deduction classic).

(** The same formula is refuted in R by a genuine accepting trace.
    This proof does not invoke [deduction] or [witness]. *)
Theorem counterinstance classic p w (accept : Trace.accepts p w) :
  @derives 0 [] (neg (sentence classic)).
Proof.
 apply (Specialize.refute (Nat.max p w)).
 - exact (proj1 (Inference.certified _ _ (Hilbert.certificate_ok (Instance.source classic)))).
 - exact (@Trace.rejects_target classic p w _ (Nat.le_max_l _ _) (Nat.le_max_r _ _) accept _).
Qed.

Print Assumptions deduction.
Print Assumptions witness.
Print Assumptions counterinstance.
