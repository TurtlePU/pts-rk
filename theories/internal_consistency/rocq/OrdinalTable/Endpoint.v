(** The stopped report compares the same selected score against the standard
    physical seed at the requested height. The selected fields and the
    translated sentence are shared with the hierarchy interpretation. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories Hilbert.
From Uniform Require Import Language.
From TableHierarchy Require Language.
From ModelChoice Require Selected.
From SelectedModel Require Certificate Selection.
From OrdinalTable Require Read.
Import ListNotations FirstOrder FunctionalSyntax.
Module C := SelectedModel.Certificate.
Definition claim i := Hw.Syntax.Ex (Hw.Theories.numeral i).

Theorem from_report {n} G (b:term n) xs i (chosen:C.report G b xs) :
 derives G(fm(C.table xs)(TableHierarchy.Language.sentence(claim i))).
Proof.
 apply (Read.axiom_at G (Selected.registers xs) (C.table xs) i).
 - repeat split;reflexivity.
 - exact (proj2(proj2(C.facts G b xs chosen))).
 - exact (C.cofinal G b xs chosen i).
Qed.
Theorem stopped i : @derives 0 [] (implication Selection.stopped (Selection.sentence(claim i))).
Proof. apply Selection.from_report;intros; eapply from_report;eassumption. Qed.
Theorem checked i :
 Theories.check_proof Theories.THFinite (Hilbert.ax_certificate (Theories.HNumeral i) (claim i)) (claim i)=true /\
 @derives 0 [] (implication Selection.stopped (Selection.sentence(claim i))).
Proof. split;[apply Hilbert.check_ax,Theories.numeral_axiom_accepted|apply stopped]. Qed.
Print Assumptions from_report.
Print Assumptions stopped.
Print Assumptions checked.
