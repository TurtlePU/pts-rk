(** Typing uniqueness and stability by finite ORIGINAL certificate witnesses.
    The only joins used are the counted annotated parallel diagrams. Native
    typing uniqueness, subject reduction and type stability are not premises. *)
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes
  CertificateEqualityOperations CertificatePackets CertificateTypingViews
  CertificateConversionBounds CertificateParallelErasure CertificateSubjectReduction.

Module CertificateTypeStability.
Import NativeProofCodes.NativeProofCodes
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificatePackets.CertificatePackets CertificateTypingViews.CertificateTypingViews
  CertificateConversionBounds.CertificateConversionBounds
  CertificateParallelErasure.CertificateParallelErasure
  CertificateSubjectReduction.CertificateSubjectReduction.

Lemma sort_rigid n (e : EqualityCode n) a b : witnessed e (𝓤 a) (𝓤 b) -> a = b.
Proof. intros [HC [HS HT]]; eapply checked_sort_rigid; eassumption. Qed.

Lemma between n (e d f : EqualityCode n) A A' B B' :
  witnessed e A' A -> witnessed d A' B' -> witnessed f B' B ->
  witnessed (Transitivity (Symmetry e) (Transitivity d f)) A B.
Proof.
  intros HE HD HF; eapply trans_witnessed;
    [apply symmetry_witnessed; exact HE | eapply trans_witnessed; eassumption].
Qed.

Theorem uniqueness n (t : Term nat n) : forall G A B,
  CertificateFor G t A -> CertificateFor G t B ->
  exists e, witnessed e A B.
Proof.
  induction t as [n s|n A IHA B IHB|n i|n Ann IHAnn b IHb|n f IHf u IHu];
    intros G X Y P Q.
  - destruct (sort_view _ _ _ _ P) as [e HE],
      (sort_view _ _ _ _ Q) as [f HF].
    exists (Transitivity (Symmetry e) f);
      eapply trans_witnessed; [apply symmetry_witnessed; exact HE | exact HF].
  - destruct (product_view _ _ _ _ _ P) as [a [b [PA [PB [e HE]]]]],
      (product_view _ _ _ _ _ Q) as [c [d [QA [QB [f HF]]]]].
    destruct (IHA _ _ _ PA QA) as [eA HA], (IHB _ _ _ PB QB) as [eB HB].
    apply sort_rigid in HA,HB; subst c d.
    exists (Transitivity (Symmetry e) f);
      eapply trans_witnessed; [apply symmetry_witnessed; exact HE | exact HF].
  - destruct (variable_view _ _ _ _ P) as [e HE],
      (variable_view _ _ _ _ Q) as [f HF].
    exists (Transitivity (Symmetry e) f);
      eapply trans_witnessed; [apply symmetry_witnessed; exact HE | exact HF].
  - destruct (lambda_view _ _ _ _ _ P) as [a [B [PA [PB [e HE]]]]],
      (lambda_view _ _ _ _ _ Q) as [c [D [QA [QB [f HF]]]]].
    destruct (IHb _ _ _ PB QB) as [d HD].
    exists (Transitivity (Symmetry e) (Transitivity (eq_product (Refl Ann) d) f)).
    eapply between; [exact HE | | exact HF].
    apply product_witnessed; [repeat split; reflexivity | exact HD].
  - destruct (application_view _ _ _ _ _ P) as [A [B [PF [PU [e HE]]]]],
      (application_view _ _ _ _ _ Q) as [C [D [QF [QU [g HF]]]]].
    destruct (IHf _ _ _ PF QF) as [d HD].
    destruct (project_product _ _ _ _ _ _ HD) as [a [b [HA [HB _]]]].
    exists (Transitivity (Symmetry e) (Transitivity (substitute_equality b u) g)).
    eapply between; [exact HE | apply substitute_witnessed; exact HB | exact HF].
Qed.

Theorem stability n G (HG : @ContextPacket n G) t u A B
  (P : CertificateFor G t A) (Q : CertificateFor G u B) e :
  witnessed e t u -> exists d, witnessed d A B.
Proof.
  intros [HC [ES ET]].
  destruct (checked_join _ e HC) as [v [HT HU]]; rewrite ES in HT; rewrite ET in HU.
  destruct (path_preserves _ _ _ _ HT G HG A P) as [PV],
    (path_preserves _ _ _ _ HU G HG B Q) as [QV].
  exact (uniqueness _ v G A B PV QV).
Qed.

Theorem classifier_grade n G (HG : @ContextPacket n G) t u a b
  (P : CertificateFor G t (𝓤 a)) (Q : CertificateFor G u (𝓤 b)) e :
  witnessed e t u -> a = b.
Proof.
  intro HE; destruct (stability _ _ HG _ _ _ _ P Q e HE) as [d HD].
  eapply sort_rigid; exact HD.
Qed.

End CertificateTypeStability.
Print Assumptions CertificateTypeStability.uniqueness.
Print Assumptions CertificateTypeStability.stability.
Print Assumptions CertificateTypeStability.classifier_grade.
