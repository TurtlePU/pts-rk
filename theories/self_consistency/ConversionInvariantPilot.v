(** A native feasibility test for the conversion part of the source invariant.
    Merely comparing completed normal outputs is not transitive: a divergent
    middle term makes both comparisons vacuous.  Transporting an EXISTING
    normal reduct in both directions is transitive and respects every original
    untyped beta conversion, including the independent equality certificates.

    These are Rocq propositions about the ORIGINAL annotated syntax, not PTS
    inhabitants.  In particular the confluence/strip argument below has not
    been internalized, and no successful normalization is an admission field. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction DefEq Confluence AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  NormalFormCoherence ApplicationInvariantPilot.

Module ConversionInvariantPilot.
Module N := NormalFormCoherence.NormalFormCoherence.
Module A := ApplicationInvariantPilot.ApplicationInvariantPilot.
Import NativeProofCodes.NativeProofCodes.

Definition NormalOutputAgreement {n} (a b : Term nat n) : Prop :=
  forall u v, N.NormalizesTo a u -> N.NormalizesTo b v -> u = v.

Theorem normal_output_agreement_reflexive {n} (a : Term nat n) :
  NormalOutputAgreement a a.
Proof.
  intros u v Hu Hv; eapply N.normal_outputs_coherent;
    [reflexivity | exact Hu | exact Hv].
Qed.

Theorem normal_output_agreement_symmetric {n} (a b : Term nat n) :
  NormalOutputAgreement a b -> NormalOutputAgreement b a.
Proof. intros H u v Hu Hv; symmetry; exact (H v u Hv Hu). Qed.

(** The middle term here is genuinely divergent, not the weakly-normalizing
    untyped detour from InvariantObstructions.  No accepted conversion between
    the two distinct sorts is asserted. *)
Theorem normal_output_agreement_counterexample :
  NormalOutputAgreement (𝓤 0) A.omega /\
  NormalOutputAgreement A.omega (𝓤 1) /\
  ~ NormalOutputAgreement (@𝓤 nat 0 0) (𝓤 1).
Proof.
  split.
  - intros u v Hu Hv; exfalso; exact (A.omega_no_normalizes v Hv).
  - split.
    + intros u v Hu Hv; exfalso; exact (A.omega_no_normalizes u Hu).
    + intro H.
      assert (H0 : N.NormalizesTo (@𝓤 nat 0 0) (𝓤 0)).
      { split; [reflexivity | reflexivity]. }
      assert (H1 : N.NormalizesTo (@𝓤 nat 0 1) (𝓤 1)).
      { split; [reflexivity | reflexivity]. }
      specialize (H _ _ H0 H1); discriminate.
Qed.

Theorem normal_output_agreement_not_transitive :
  ~ (forall a b c : Term nat 0,
    NormalOutputAgreement a b -> NormalOutputAgreement b c ->
    NormalOutputAgreement a c).
Proof.
  intros H.
  destruct normal_output_agreement_counterexample as [H0 [H1 H01]].
  apply H01; exact (H _ _ _ H0 H1).
Qed.

(** This stronger relation does not require every term to normalize.  It
    preserves any supplied normal reduct, including through an untyped
    intermediate.  Normality is a property of the OUTPUT, not admission. *)
Definition NormalReductsForward {n} (a b : Term nat n) : Prop :=
  forall u, normalb u = true -> reduces_to nat n a u -> reduces_to nat n b u.

Definition NormalReductTransport {n} (a b : Term nat n) : Prop :=
  NormalReductsForward a b /\ NormalReductsForward b a.

Theorem normal_reduct_forward_reflexive {n} (a : Term nat n) :
  NormalReductsForward a a.
Proof. intros u HN H; exact H. Qed.

Theorem normal_reduct_forward_transitive {n} (a b c : Term nat n) :
  NormalReductsForward a b -> NormalReductsForward b c ->
  NormalReductsForward a c.
Proof. intros Hab Hbc u HN H; exact (Hbc u HN (Hab u HN H)). Qed.

Theorem normal_reduct_transport_reflexive {n} (a : Term nat n) :
  NormalReductTransport a a.
Proof. split; apply normal_reduct_forward_reflexive. Qed.

Theorem normal_reduct_transport_symmetric {n} (a b : Term nat n) :
  NormalReductTransport a b -> NormalReductTransport b a.
Proof. intros [Hab Hba]; split; assumption. Qed.

Theorem normal_reduct_transport_transitive {n} (a b c : Term nat n) :
  NormalReductTransport a b -> NormalReductTransport b c ->
  NormalReductTransport a c.
Proof.
  intros [Hab Hba] [Hbc Hcb]; split;
    eapply normal_reduct_forward_transitive; eassumption.
Qed.

Theorem normal_reduct_transport_normalizes {n} (a b u : Term nat n) :
  NormalReductTransport a b -> N.NormalizesTo a u -> N.NormalizesTo b u.
Proof. intros [Hab Hba] [H HN]; split; [exact (Hab u HN H) | exact HN]. Qed.

Theorem normal_reduct_transport_agreement {n} (a b : Term nat n) :
  NormalReductTransport a b -> NormalOutputAgreement a b.
Proof.
  intros H u v Hu Hv; apply (normal_output_agreement_reflexive b u v).
  - eapply normal_reduct_transport_normalizes; eassumption.
  - exact Hv.
Qed.

(** This is the substantive native strip law.  It uses untyped confluence,
    then the normality of u; it does not use strong normalization of a or b.
    An internal counterpart, including substitution and binder congruence,
    remains an explicit obligation of the proposed interpretation. *)
Theorem reduction_strip_to_normal {n} (a b u : Term nat n) :
  reduces_to nat n a b -> normalb u = true ->
  reduces_to nat n a u -> reduces_to nat n b u.
Proof.
  intros Hab HN Hau.
  destruct (step_diamond a b u Hab Hau) as [w [Hbw Huw]].
  pose proof (N.normal_path_identity u w HN Huw) as E.
  subst w; exact Hbw.
Qed.

Theorem step_strip_to_normal {n} (a b u : Term nat n) :
  step nat n a b -> normalb u = true ->
  reduces_to nat n a u -> reduces_to nat n b u.
Proof.
  intros H; apply reduction_strip_to_normal; apply rtc_in; exact H.
Qed.

Theorem reduction_normal_reduct_transport {n} (a b : Term nat n) :
  reduces_to nat n a b -> NormalReductTransport a b.
Proof.
  intro H; split; intros u HN Hu.
  - eapply reduction_strip_to_normal; eassumption.
  - eapply rtc_trans; eassumption.
Qed.

Theorem step_normal_reduct_transport {n} (a b : Term nat n) :
  step nat n a b -> NormalReductTransport a b.
Proof. intro H; apply reduction_normal_reduct_transport, rtc_in; exact H. Qed.

Theorem conversion_normal_reduct_transport {n} (a b : Term nat n) :
  a =ᵝ b -> NormalReductTransport a b.
Proof.
  intro H; apply def_equiv_prop in H as [w [Haw Hbw]].
  eapply normal_reduct_transport_transitive with (b := w).
  - apply reduction_normal_reduct_transport; exact Haw.
  - apply normal_reduct_transport_symmetric,
      reduction_normal_reduct_transport; exact Hbw.
Qed.

(** This induction is over the independent source equality syntax.  Its
    transitivity junction is the checker's actual syntax comparison; there
    is no typing or normalization premise on the intermediate source term. *)
Theorem equality_code_normal_reduct_transport {n} (p : EqualityCode n) :
  equality_check p = true ->
  NormalReductTransport (equality_source p) (equality_target p).
Proof.
  induction p; cbn; intro H.
  - apply normal_reduct_transport_reflexive.
  - apply step_normal_reduct_transport, step_code_sound.
  - apply normal_reduct_transport_symmetric; auto.
  - repeat rewrite andb_true_iff in H.
    destruct H as [[Hp Hq] E]; apply term_eqb_correct in E.
    eapply normal_reduct_transport_transitive with (b := equality_target p1).
    + apply IHp1; exact Hp.
    + rewrite E; apply IHp2; exact Hq.
Qed.

Theorem equality_code_normalizes {n} (p : EqualityCode n) (u : Term nat n) :
  equality_check p = true -> N.NormalizesTo (equality_source p) u ->
  N.NormalizesTo (equality_target p) u.
Proof.
  intros H; apply normal_reduct_transport_normalizes,
    equality_code_normal_reduct_transport; exact H.
Qed.

End ConversionInvariantPilot.
