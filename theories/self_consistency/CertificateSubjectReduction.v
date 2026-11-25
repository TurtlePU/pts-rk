(** Subject reduction with actual ORIGINAL checked certificate witnesses.
    Classifier formation, binder transport and product projection are explicit
    certificate constructions. No native subject-reduction/type-stability
    theorem is used. Bounds for this whole transformation remain separate. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import Syntax Context Confluence.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateSubstitution
  CertificateEqualityOperations CertificatePackets CertificateClassifier
  CertificateTypingViews CertificateConversionBounds CertificateParallelTraces
  CertificateParallelErasure.

Module CertificateSubjectReduction.
Import NativeProofCodes.NativeProofCodes
  CertificateSubstitution.CertificateSubstitution
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificatePackets.CertificatePackets CertificateClassifier.CertificateClassifier
  CertificateTypingViews.CertificateTypingViews
  CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelTraces.CertificateParallelTraces
  CertificateParallelErasure.CertificateParallelErasure.

Definition substitute_equality {n} (e : EqualityCode (S n)) (u : Term nat n) :=
  replace_equality e (fin_match u (fun i => var i)).

Lemma substitute_witnessed n (e : EqualityCode (S n)) A B u :
  witnessed e A B -> witnessed (substitute_equality e u) (A ◁ u) (B ◁ u).
Proof.
  intros [HC [ES ET]]; unfold substitute_equality; split.
  - apply replace_equality_checked; exact HC.
  - destruct (replace_equality_endpoints _ e _ (fin_match u (fun i => var i)))
      as [HS HT]; rewrite HS,HT,ES,ET; split; reflexivity.
Qed.

Theorem instruction_preserves n (s : instruction n) : forall G,
  ContextPacket G -> forall T, CertificateFor G (source s) T ->
  inhabited (CertificateFor G (target s) T).
Proof.
  induction s as [n t|n a IHa b IHb|n a IHa b IHb|
    n f IHf u IHu|n Ann b IHb u IHu]; intros G HG T P;
    cbn [source target] in *.
  - constructor; exact P.
  - destruct (classify HG P) as [r PC].
    destruct (product_view _ _ _ _ _ P) as [i [j [PA [PB [e HE]]]]].
    destruct (IHa G HG _ PA) as [PA'].
    destruct (IHb _ (extend_context HG PA) _ PB) as [PB'].
    pose (PB'' := binder_certificate PA (erase a) (erase_correct _ a) PB').
    constructor; exact (conversion_certificate (product_certificate PA' PB'') PC e HE).
  - destruct (classify HG P) as [r PC].
    destruct (lambda_view _ _ _ _ _ P) as [i [C [PA [PB [e HE]]]]].
    destruct (IHa G HG _ PA) as [PA'].
    destruct (IHb _ (extend_context HG PA) _ PB) as [PB'].
    pose (PB'' := binder_certificate PA (erase a) (erase_correct _ a) PB').
    constructor; refine (conversion_certificate (lambda_certificate PA' PB'') PC
      (Transitivity (eq_product (Symmetry (erase a)) (Refl C)) e) _).
    eapply trans_witnessed; [|exact HE].
    apply product_witnessed; [apply symmetry_witnessed,erase_correct |];
      repeat split; reflexivity.
  - destruct (classify HG P) as [r PC].
    destruct (application_view _ _ _ _ _ P) as [A [B [PF [PU [e HE]]]]].
    destruct (IHf G HG _ PF) as [PF'], (IHu G HG _ PU) as [PU'].
    constructor; refine (conversion_certificate (application_certificate PF' PU') PC
      (Transitivity (equal_substitution B (Symmetry (erase u))) e) _).
    eapply trans_witnessed; [|exact HE].
    apply equal_substitution_witnessed,symmetry_witnessed,erase_correct.
  - destruct (classify HG P) as [r PC].
    destruct (application_view _ _ _ _ _ P) as [A [B [PF [PU [e HE]]]]].
    destruct (lambda_view _ _ _ _ _ PF) as [i [C [PA [PB [f HF]]]]].
    destruct (project_product _ f _ _ _ _ HF) as [d [c [HD [HC _]]]].
    destruct (IHb _ (extend_context HG PA) _ PB) as [PB'].
    destruct (IHu G HG _ PU) as [PU'].
    pose (PU'' := conversion_certificate PU' PA (Symmetry d)
      (symmetry_witnessed _ _ _ _ HD)).
    constructor; refine (conversion_certificate (substitution_certificate PB' PU'') PC
      (Transitivity (equal_substitution C (Symmetry (erase u)))
        (Transitivity (substitute_equality c (source u)) e)) _).
    eapply trans_witnessed.
    + apply equal_substitution_witnessed,symmetry_witnessed,erase_correct.
    + eapply trans_witnessed; [apply substitute_witnessed; exact HC | exact HE].
Qed.

Theorem parallel_preserves n (t u : Term nat n) : par_step nat n t u ->
  forall G, ContextPacket G -> forall T, CertificateFor G t T ->
  inhabited (CertificateFor G u T).
Proof.
  intros H G HG T P.
  destruct (instruction_complete _ _ _ H) as [s [ES ET]].
  rewrite <- ET; apply instruction_preserves with (G := G); [exact HG |].
  rewrite ES; exact P.
Qed.

Theorem path_preserves n k (t u : Term nat n) : path k t u ->
  forall G, ContextPacket G -> forall T, CertificateFor G t T ->
  inhabited (CertificateFor G u T).
Proof.
  intro H; induction H; intros G HG T P.
  - constructor; exact P.
  - destruct (parallel_preserves _ _ _ H G HG T P) as [Q]; eapply IHpath; eassumption.
Qed.

End CertificateSubjectReduction.
Print Assumptions CertificateSubjectReduction.instruction_preserves.
Print Assumptions CertificateSubjectReduction.parallel_preserves.
Print Assumptions CertificateSubjectReduction.path_preserves.
