(** Certificate forms of the three rank-transport obligations used by the
    positive producer. Every returned typing witness passes the original
    six-rule checker. This closes the qualitative certificate construction;
    original-input bounds and object-language EA deductions are not asserted. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes
  CertificateEqualityOperations CertificatePackets CertificateClassifier
  CertificateTypingViews CertificateParallelErasure CertificateTypeStability.

Module CertificateRankTransport.
Import NativeProofCodes.NativeProofCodes
  CertificateEqualityOperations.CertificateEqualityOperations
  CertificatePackets.CertificatePackets CertificateClassifier.CertificateClassifier
  CertificateTypingViews.CertificateTypingViews
  CertificateParallelErasure.CertificateParallelErasure
  CertificateTypeStability.CertificateTypeStability.

Theorem variable_classifier n G (HG : @ContextPacket n G) i T a
  (PD : CertificateFor G (G !! i) (𝓤 a))
  (PV : CertificateFor G (var i) T) :
  inhabited (CertificateFor G T (𝓤 a)).
Proof.
  destruct (classify HG PV) as [r PT].
  destruct (variable_view _ _ _ _ PV) as [e HE].
  pose proof (classifier_grade _ _ HG _ _ _ _ PD PT e HE) as E; subst r.
  constructor; exact PT.
Qed.

Definition unshrink_packet m n (G : Ctx nat (S m+n)) t T
  (p : CertificateFor (shrink G) t T) :
  CertificateFor G (rename up t) (rename up T).
Proof.
  induction m; dependent elimination G.
  - exact (weaken_packet p t0).
  - rewrite <- (shift_up (m := S m) t), <- (shift_up (m := S m) T).
    apply weaken_packet; apply IHm; exact p.
Defined.

Theorem selected_classifier_grade m n (G : Ctx nat (S m+n))
  (HG : ContextPacket G) T a
  (PD : CertificateFor (shrink G) (squeeze G) (𝓤 a))
  (PV : CertificateFor G (var division) T) :
  inhabited (CertificateFor G T (𝓤 a)).
Proof.
  apply variable_classifier with (HG := HG) (i := division); [|exact PV].
  rewrite <- squeeze_prop; exact (unshrink_packet m n G _ _ PD).
Qed.

Lemma product_grade n G A B s (P : @CertificateFor n G (Π A B) (𝓤 s)) :
  exists a b (PA : CertificateFor G A (𝓤 a))
    (PB : CertificateFor (G & A) B (𝓤 b)), s = Nat.max (S a) b.
Proof.
  destruct (product_view _ _ _ _ _ P) as [a [b [PA [PB [e HE]]]]].
  exists a,b,PA,PB; symmetry; eapply sort_rigid; exact HE.
Qed.

Theorem application_classifier_bound r n G (HG : @ContextPacket n G) f x T A B s
  (PT : CertificateFor G (app f x) T) (PX : CertificateFor G x A) e
  (PP : CertificateFor G (Π A B) (𝓤 s)) :
  witnessed e T (B ◁ x) -> s <= r ->
  exists b (PB : CertificateFor G T (𝓤 b)), b <= r.
Proof.
  intros HE HR; destruct (product_grade _ _ _ _ _ PP) as [a [b [PA [PB HS]]]].
  destruct (classify HG PT) as [k PK].
  pose (PS := substitution_certificate PB PX).
  pose proof (classifier_grade _ _ HG _ _ _ _ PK PS e HE) as E; subst k.
  exists b,PK; lia.
Qed.

Theorem lambda_inputs_bounded k n G (HG : @ContextPacket n G) Ann body A B u s
  (PF : CertificateFor G (lam Ann body) (Π A B))
  (PU : CertificateFor G u A) (PP : CertificateFor G (Π A B) (𝓤 s)) :
  s <= S k -> exists a C (PA : CertificateFor G Ann (𝓤 a))
    (PB : CertificateFor (G & Ann) body C) (PU' : CertificateFor G u Ann), a <= k.
Proof.
  intro HS; destruct (product_grade _ _ _ _ _ PP) as [a [b [PA [PB HR]]]].
  destruct (lambda_view _ _ _ _ _ PF) as [j [C [PAnn [PBody [e HE]]]]].
  destruct (project_product _ _ _ _ _ _ HE) as [d [c [HD [HC _]]]].
  pose proof (classifier_grade _ _ HG _ _ _ _ PAnn PA d HD) as E; subst j.
  exists a,C,PAnn,PBody,
    (conversion_certificate PU PAnn (Symmetry d) (symmetry_witnessed _ _ _ _ HD)).
  lia.
Qed.

End CertificateRankTransport.
Print Assumptions CertificateRankTransport.selected_classifier_grade.
Print Assumptions CertificateRankTransport.application_classifier_bound.
Print Assumptions CertificateRankTransport.lambda_inputs_bounded.
