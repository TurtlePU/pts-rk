(** Separate z <> z and derive the literal existence of the empty ordinal
    using that separation witness. The rows have no completion hypotheses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Robinson Require FiniteFold.
From AppendixA Require FiniteCodes.
From UniformLogic Require Branch Contract.
From UniformTest Require Order Ordinal Admission Separation.
From UniformEmpty Require Carrier Presentation.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Local Abbreviation tr := Presentation.translate.

Theorem separate r {n} G (c : Carrier.carrier n) (env : nat -> term n)
 (admit_zero : derives G (Carrier.domain c zero)) :
 derives G (tr r c env Separation.instance).
Proof.
  apply Contract.exists_read. apply (existential_intro _ _ _ zero), conjunction_intro.
  - change (derives G (instantiate (Carrier.domain (Carrier.lift c) (variable fzero)) zero)).
    rewrite Presentation.domain_instance. exact admit_zero.
  - apply universal_intro, implication_intro.
    cbn [Separation.instance Theories.separation_formula Separation.impossible Separation.z
      Theories.mem H.Iff H.And H.ren H.up_ren H.ren_term Presentation.translate Presentation.value
      Branch.bind instantiate fsubst neg Presentation.membership Order.member tsubst lift_sub fin_match trename].
    apply Ordinal.both.
    + apply implication_intro, source_ex_falso.
      eapply implication_elim; [apply (Order.first_empty _ false (variable fzero)), equality_refl|
        eapply conjunction_left; apply Branch.here].
    + apply implication_intro, source_ex_falso.
      eapply implication_elim; [apply Branch.here|apply implication_intro, implication_intro].
      eapply implication_elim; [apply Branch.here|apply equality_refl].
Qed.

Lemma all_map {n} G (D A B : formula (S n))
 (src : derives G (universal (implication D A)))
 (step : forall J, derives J A -> derives J B) : derives G (universal (implication D B)).
Proof.
 eapply implication_elim; [|exact src]. apply implication_intro, universal_intro, implication_intro.
 apply step. pose (p := implication D A).
 assert (known : derives (D :: map (frename fsucc) (universal p :: G))
                         (universal (frename (weak fsucc) p))).
 { apply hypothesis; right; now left. }
 pose proof (universal_elim _ _ _ (variable fzero) known) as read.
 rewrite Branch.open_fresh in read. eapply implication_elim; [exact read|apply Branch.here].
Qed.

Local Lemma and_left {n} G (A B : formula n) (ab : derives G (neg (implication A (neg B)))) :
 derives G A.
Proof.
 apply classical, implication_intro. eapply implication_elim; [apply Branch.under; exact ab|].
 apply implication_intro, implication_intro. eapply implication_elim;
 [apply Branch.under,Branch.under,Branch.here|apply Branch.under,Branch.here].
Qed.

Local Lemma ex_map {n} G (a b : formula (S n)) (d : derives G (existential a))
 (step : derives (a :: map (frename fsucc) G) b) : derives G (existential b).
Proof.
 eapply existential_elim; [exact d|].
 apply (existential_intro _ _ _ (variable fzero)); rewrite Branch.open_fresh; exact step.
Qed.

Theorem from_separation r {n} G (c : Carrier.carrier n) (env : nat -> term n)
 (s : derives G (tr r c env Separation.instance)) :
 derives G (tr r c env (Admission.admitted 0)).
Proof.
 apply Contract.exists_read. eapply ex_map; [exact (Contract.exists_write G _ _ s)|].
 apply conjunction_intro; [eapply conjunction_left; apply Branch.here|].
 eapply all_map; [eapply conjunction_right; apply Branch.here|].
 intros J iff0. apply implication_intro.
 pose proof (and_left _ _ _ iff0) as forward.
 eapply implication_elim; [eapply implication_elim; [apply Branch.under;exact forward|apply Branch.here]|].
 apply implication_intro, implication_intro.
 eapply implication_elim; [apply Branch.here|apply equality_refl].
Qed.

Lemma native_zero_row i : ~ FiniteCodes.member i 0.
Proof. intro edge; pose proof (FiniteCodes.member_smaller _ _ edge); lia. Qed.

Print Assumptions separate.
Print Assumptions from_separation.
