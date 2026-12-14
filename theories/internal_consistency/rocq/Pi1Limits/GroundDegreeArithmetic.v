(** The actual functional R proof terms use the same observation and arithmetic
    constants at every recursion step. Check their annotated interiors once. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRCheck.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRProofs
 DirectRFirstOrder DirectRFunctionalSyntax.
From Pi1Limits Require Import GroundDegree.
Import ListNotations Codes Foundations.

From Pi1Limits Require Import GroundDegreeStock.

Local Abbreviation built := (applications stock).
Ltac member t xs :=
  lazymatch xs with
  | t :: ?rest => left; reflexivity
  | _ :: ?rest => right; member t rest
  end.
Ltac literal :=
  match goal with
  | |- applications stock ?t =>
      apply constant; let xs := eval unfold stock in stock in member t xs
  end.

Lemma numbers n : built (numeral n).
Proof. induction n; cbn [numeral]; [literal|apply apply_two; [literal|assumption]]. Qed.
Lemma observations n : built (observed_numeral n).
Proof.
  induction n; cbn [observed_numeral gS apps fold_left];
    [literal|apply apply_two; [apply apply_two; [literal|apply numbers]|assumption]].
Qed.
Lemma admissions n : built (admitted_numeral n).
Proof.
  induction n; cbn [admitted_numeral apps fold_left];
    [literal|apply apply_two; [apply apply_two; [literal|apply numbers]|assumption]].
Qed.

Ltac arithmetic_tree :=
  lazymatch goal with
  | |- applications _ (numeral _) => apply numbers
  | |- applications _ (observed_numeral _) => apply observations
  | |- applications _ (app _ _) => apply apply_two; arithmetic_tree
  | |- applications _ (Kernel.observed_numeral _) => apply observations
  | |- applications _ ?x => first [assumption | literal | fail 1 "unhandled ground field" x]
  end.

Lemma addition_tree m n : built (Kernel.ground_add_proof m n).
Proof.
  induction m; cbn [Kernel.ground_add_proof]; cbv beta iota zeta delta [Kernel.eT Kernel.eSucc Kernel.dS Kernel.dA Kernel.gA Kernel.gS Kernel.apps fold_left];
    arithmetic_tree.
Qed.
Lemma multiplication_tree m n : built (Kernel.ground_mul_proof m n).
Proof.
  induction m; cbn [Kernel.ground_mul_proof]; cbv beta iota zeta delta [Kernel.eT Kernel.eAdd Kernel.eR Kernel.dS Kernel.dA Kernel.dM Kernel.gA Kernel.gS Kernel.gM Kernel.apps fold_left];
    repeat lazymatch goal with
    | |- applications _ (app _ _) => apply apply_two
    end; lazymatch goal with
    | |- applications _ (Kernel.ground_add_proof _ _) => apply addition_tree
    | _ => arithmetic_tree end.
Qed.
Lemma order_tree i j : built (Kernel.ground_order_proof i j).
Proof.
  induction j; cbn [Kernel.ground_order_proof]; [|destruct (i =? S j)];
    cbv beta iota zeta delta [Kernel.lT Kernel.lSucc Kernel.lR Kernel.gS Kernel.apps fold_left]; arithmetic_tree.
Qed.

Definition refuter k :=
  app (app (app reject_at (numeral k)) (admitted_numeral k)) (Kernel.ground_order_proof 0 k).
Lemma refuter_typed k : Typed ε (refuter k) target.
Proof.
  pose proof (tApp reject_at_typed (numeral_typed k)) as H.
  unfold reject_type in H. rewrite !subst_arrow in H.
  unfold GoodAt, LeAt in H.
  rewrite !subst_app, !subst_closed, !subst_V0, !lift_closed_zero in H.
  exact (arrow_application _ _ _ _ _
    (arrow_application _ _ _ _ _ H (admitted_numeral_typed k))
    (Kernel.ground_order_typed 0 k (Nat.le_0_l k))).
Qed.

Theorem ground_families m n :
 bounded ε (numeral n) cap /\ bounded ε (admitted_numeral n) cap /\
 bounded ε (Kernel.ground_add_proof m n) cap /\ bounded ε (Kernel.ground_mul_proof m n) cap /\
 (m <= n -> bounded ε (Kernel.ground_order_proof m n) cap).
Proof.
  pose proof (application_bound stock 256 cap checked_stock) as use.
  split; [eapply use; eauto using numbers,numeral_typed|].
  split; [eapply use; eauto using admissions,admitted_numeral_typed|].
  split; [eapply use; eauto using addition_tree,Kernel.ground_add_typed|].
  split; [eapply use; eauto using multiplication_tree,Kernel.ground_mul_typed|].
  intro le; eapply use; eauto using order_tree,Kernel.ground_order_typed.
Qed.
Theorem closed_refutation k :
  Typed ε (refuter k) target /\ bounded ε (refuter k) cap /\
  RedexRanks.RedexBound ε (refuter k) cap.
Proof.
  pose proof (refuter_typed k) as typed.
  assert (tree : built (refuter k)).
  { unfold refuter. apply apply_two; [apply apply_two; [apply apply_two; [literal|apply numbers]|
      apply admissions]|apply order_tree]. }
  pose proof (application_bound stock 256 cap checked_stock _ tree _ typed) as bill.
  exact (conj typed (conj bill (semantic _ _ _ _ (proj2 bill)))).
Qed.
Print Assumptions checked_stock.
Print Assumptions ground_families.
Print Assumptions closed_refutation.
