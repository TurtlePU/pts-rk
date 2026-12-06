(** Two forward cut transfers with a classifier computable from the arithmetic
    sentence, the NAT margin and the finite axiom index alone. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Hw Require Import Theories Hilbert CertifiedProofSearch EAInterpretation
  FullNATInterpretation CertifiedForwardTranslation HSetSemantics.
From Robinson Require Import FiniteFold.

From FiniteReflection Require Reading Inference Diagram Specialize.
From CutTransfer Require Prefix.
Import FirstOrder FunctionalSyntax ListNotations.

Definition closed_at (A : Term nat 0) := { t : Term nat 0 | @typ nat RankSorts 0 ε t A }.
Definition diagram_type b sentence :=
  sentence_translation (Reading.close (Prefix.stage b) sentence).
Definition classifier phi margin b := diagram_type b (full_nat_translation margin phi).

Definition family p := sigT (fun first : nat =>
  forall b, first <= b -> closed_at (diagram_type b p)).

Definition from_certificate cert p (ok : check_proof TH cert p = true) : family p.
Proof.
  destruct (Inference.certified _ _ ok) as [auth replay].
  destruct (Prefix.covers _ auth) as [first use]. exists first; intros b enough.
  apply DirectRTheorem7.Theorem7.effective_deduction.
  apply universal_intro, universal_intro, universal_intro, implication_intro.
  apply replay, use, (Prefix.weaken_index _ _ enough), here_rule.
Defined.

Definition single_cut (classic : h_classical) phi (syntax : pi1_pred_sentenceb phi = true)
    (source : Provable TEA (ea_superexp_translation phi)) :
    sigT (fun margin => family (full_nat_translation margin phi)).
Proof.
  pose (out := h_margin_proof_search _ (ea_h_superexp_conservation classic phi syntax source)).
  exists (checked_margin out).
  apply (@from_certificate (certificate (family_checked out)) _ (certificate_ok (family_checked out))).
Defined.

Definition double_cut (classic : h_classical) phi (syntax : pi1_pred_sentenceb phi = true)
    (source : Provable TEA (ea_double_superexp_translation phi)) :
    family (full_nat_translation 0 phi).
Proof.
  pose (cert := certified_single_proof (ea_h_double_superexp_conservation classic phi syntax source)).
  exact (@from_certificate (certificate cert) _ (certificate_ok cert)).
Defined.

Definition at_level b p k : closed_at (sentence_translation
    (implication (Reading.close (Prefix.stage b) p) (Specialize.instance_at k (Prefix.stage b) p))) :=
  DirectRTheorem7.Theorem7.effective_deduction _
    (Specialize.instantiate k (Prefix.stage b) p (Prefix.genuine b)).

Definition refute b p k (bad : ~ Diagram.T.den k 0 p) :
  closed_at (sentence_translation (neg (Reading.close (Prefix.stage b) p))) :=
  DirectRTheorem7.Theorem7.effective_deduction _
    (@Specialize.refute k (Prefix.stage b) p (Prefix.genuine b) bad).

Print Assumptions single_cut.
Print Assumptions double_cut.
Print Assumptions at_level.
Print Assumptions refute.
