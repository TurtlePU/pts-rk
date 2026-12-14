(** The empty ordinal exists already in base H. Separate the contradictory
    predicate z <> z, then transport its witness through the two quantifiers
    of the literal Hw numeral. Higher numerals use the extension's schema. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories LogicalCertificates HilbertContext
  PropositionalSeeds MM0PrimitiveLogic.
Import ListNotations.

Definition admitted n := Ex (Theories.numeral n).
Local Definition z := Var 0.
Local Definition contains := mem z (Var 1).
Local Definition impossible := Not (Eq z z).
Local Definition separated := Iff contains (And (mem z (Var 2)) impossible).

Local Lemma contrapos p q (d : h_context_derives [] (Imp p q)) :
  h_context_derives [] (Imp (Not q) (Not p)).
Proof.
  pose proof (h_context_language d) as wf. cbn in wf.
  apply andb_true_iff in wf as [wp wq].
  apply h_context_deduction; [exact wq|]. apply mmc_not_intro; [exact wp|].
  eapply mmc_contradiction with (p := q).
  - eapply HC_mp; [apply mmc_context_cons, mmc_context_cons; exact d|].
    apply HC_assumption; [now left|exact wp].
  - apply HC_assumption; [right; now left|exact wq].
  - reflexivity.
Qed.

Local Lemma empty_member : h_context_derives [] (Imp separated (Not contains)).
Proof.
  apply h_context_deduction; [reflexivity|]. apply mmc_not_intro; [reflexivity|].
  assert (rel : h_context_derives [contains;separated] separated)
    by (apply HC_assumption; [right; now left|reflexivity]).
  assert (member : h_context_derives [contains;separated] contains)
    by (apply HC_assumption; [now left|reflexivity]).
  pose proof (mmc_and_right (HC_mp (mmc_iff_left rel) member)) as unequal.
  eapply mmc_contradiction with (p := Eq z z); [|exact unequal|reflexivity].
  apply HC_theorem, (D_Ax (LEqRefl z)); reflexivity.
Qed.

Theorem zero_in_H : Provable TH (admitted 0).
Proof.
  assert (body : h_context_derives [] (Imp (All separated) (empty z))).
  { apply h_context_all_map. exact empty_member. }
  assert (outer : h_context_derives []
     (Imp (All (Not (empty z))) (All (Not (All separated))))).
  { apply h_context_all_map. exact (contrapos _ _ body). }
  apply h_context_empty_provable. eapply HC_mp; [exact (contrapos _ _ outer)|].
  apply HC_theorem, (D_Ax (HSep z impossible)); reflexivity.
Qed.

Theorem zero_checked : exists lines, check_proof TH lines (admitted 0) = true.
Proof. exact (@object_checker_complete TH _ zero_in_H). Qed.

Theorem numeral_checked n :
  check_proof THFinite (ax_certificate (HNumeral n) (admitted n)) (admitted n) = true.
Proof. apply check_ax, numeral_axiom_accepted. Qed.

Print Assumptions zero_in_H.
Print Assumptions numeral_checked.
