(** Original PTS witnesses at the sentence produced by structural branch
    selection. All lifting passes through the project's R deduction calculus. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7 DirectRFunctionalCountermodel.
From Hw Require Hilbert Theories.
From UniformTest Require Admission Diagram Threshold.
Import ListNotations FirstOrder FunctionalSyntax.

Definition witness (A : formula 0) :=
  {u : Term nat 0 | @typ nat RankSorts 0 ε u (sentence_translation A)}.

Definition from_lines s i j lines p (ok : Theories.check_proof Theories.TH lines p = true) :
  witness (Diagram.sentence s (Diagram.finite i) (Diagram.finite j) p) :=
  DirectRTheorem7.Theorem7.effective_deduction _
    (Diagram.from_H _ _ _ _ (@Theories.object_checker_sound _ _ _ ok)).

Definition empty_ordinal s i j :
  witness (Threshold.test s (Diagram.finite i) (Diagram.finite j) 0) :=
  DirectRTheorem7.Theorem7.effective_deduction _
    (Diagram.from_H s i j _ Admission.zero_in_H).

Definition admitted_at_both s i j n (left : n <= i) (right : n <= j) :
  witness (Threshold.test s (Diagram.finite i) (Diagram.finite j) n) :=
  DirectRTheorem7.Theorem7.effective_deduction _
    (Threshold.both_admit s i j n left right).

Definition boundary s k :
  witness (iff (Threshold.test s (Diagram.finite k) (Diagram.finite (S k)) (S k)) (neg s)) :=
  DirectRTheorem7.Theorem7.effective_deduction _ (Threshold.adjacent s k).

Theorem missed_axiom s i j :
  let n := S (Nat.max i j) in
  let p := Admission.admitted n in
  let A := Threshold.test s (Diagram.finite i) (Diagram.finite j) n in
  Theories.check_proof Theories.THFinite (Hilbert.ax_certificate (Theories.HNumeral n) p) p = true /\
  derives [] (neg A) /\ ~ derives [] A.
Proof.
  cbn zeta. split; [apply Admission.numeral_checked|].
  pose proof (Threshold.beyond_both s i j (S (Nat.max i j)) ltac:(lia) ltac:(lia)) as refutes.
  split; [exact refutes|intro d].
  apply DirectRFunctionalCountermodel.FunctionalCountermodel.order_reflexivity_underivable.
  apply source_ex_falso. exact (implication_elim _ _ _ _ refutes d).
Qed.

Print Assumptions from_lines.
Print Assumptions empty_ordinal.
Print Assumptions admitted_at_both.
Print Assumptions boundary.
Print Assumptions missed_axiom.
