(** Linear typing-tree depth of the actual full-source compiler. Expanded
    term/equality fields may be large; they do not increase this depth. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes ExplicitJudgments
  ExplicitRuleCodes ExplicitSourceSize ExplicitCertificateCompiler
  CertificateRenaming CertificateSubstitution CertificatePackets
  CertificateClassifierErasure CertificateClassifierBounds.

Module ExplicitCompilerDepth.
Import NativeProofCodes.NativeProofCodes ExplicitJudgments.ExplicitJudgments
  ExplicitRuleCodes.ExplicitRuleCodes ExplicitSourceSize.ExplicitSourceSize
  ExplicitCertificateCompiler.ExplicitCertificateCompiler CertificateRenaming.CertificateRenaming
  CertificateSubstitution.CertificateSubstitution CertificatePackets.CertificatePackets
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateClassifierBounds.CertificateClassifierBounds.

Definition context_depth {n G} (H : @ContextPacket n G) D :=
  forall i, height (raw (projT2 (H i))) <= D.
Definition typing_depth {n G t A}
  (P : (@ContextPacket n G * TypedPacket G t A)%type) D :=
  context_depth (fst P) D /\ height (raw (term_certificate (snd P))) <= D /\
  height (raw (classifier_certificate (snd P))) <= D.
Definition equality_depth {n G t u A}
  (P : (@ContextPacket n G * EqualityPacket G t u A)%type) D :=
  context_depth (fst P) D /\ height (raw (left_certificate (snd P))) <= D /\
  height (raw (right_certificate (snd P))) <= D /\
  height (raw (equality_classifier (snd P))) <= D.

Lemma context_mono n G (H : @ContextPacket n G) D E :
  context_depth H D -> D <= E -> context_depth H E.
Proof. intros HD HE i; specialize (HD i); lia. Qed.
Lemma extension_depth n G A a (H : @ContextPacket n G)
  (P : CertificateFor G A (𝓤 a)) D :
  context_depth H D -> height (raw P) <= D -> context_depth (extend_context H P) D.
Proof.
  intros HH HP i; dependent elimination i as [fzero | fsucc j].
  - change (height (rename_certificate (raw P) fsucc) <= D); rewrite renamed_height; exact HP.
  - specialize (HH j); cbn; destruct (H j) as [b Q].
    change (height (rename_certificate (raw Q) fsucc) <= D); rewrite renamed_height; exact HH.
Qed.

Lemma parts_depth n G A B T (P : @CertificateFor n G (Π A B) T) :
  height (raw (snd (projT2 (projT2 (product_parts P))))) <= height (raw P).
Proof.
  pose proof (parts_height _ (raw P)) as HB.
  rewrite (extract_parts _ (raw P) _ _ _ (proj1 (raw_checked P))
    (proj1 (proj2 (raw_checked P)))) in HB; exact HB.
Qed.
Lemma substitution_depth n G A t T u (P : @CertificateFor (S n) (G & A) t T)
  (Q : CertificateFor G u A) :
  height (raw (substitution_certificate P Q)) <= height (raw P) + height (raw Q).
Proof.
  cbn [substitution_certificate raw]; apply replaced_height.
  intro i; dependent elimination i as [fzero | fsucc j];
    cbn [fin_match variable_certificate raw height]; lia.
Qed.
Lemma binder_depth n G A A' a t T (PA : @CertificateFor n G A (𝓤 a))
  e (HE : CertificateEqualityOperations.CertificateEqualityOperations.witnessed e A A')
  (P : CertificateFor (G & A) t T) :
  height (raw (binder_certificate PA e HE P)) <= height (raw P) + S (height (raw PA)).
Proof.
  cbn [binder_certificate raw]; apply replaced_height.
  intro i; dependent elimination i as [fzero | fsucc j].
  - cbn [fin_match conversion_certificate variable_certificate weaken_packet raw height].
    rewrite renamed_height; lia.
  - cbn [fin_match variable_certificate raw height]; lia.
Qed.

Ltac source_arithmetic :=
  cbn [context_size typing_size equality_size] in *; unfold local_mass in *; lia.
Ltac unpack_depth :=
  repeat match goal with
  | IH : typing_depth (compile_typing ?d) _ |- _ =>
    let C := fresh "C" in let P := fresh "P" in
    destruct (compile_typing d) as [C P]; cbn [typing_depth fst snd] in IH;
    destruct IH as [? [? ?]]
  | IH : equality_depth (compile_equal ?d) _ |- _ =>
    let C := fresh "C" in let P := fresh "P" in
    destruct (compile_equal d) as [C P]; cbn [equality_depth fst snd] in IH;
    destruct IH as [? [? [? ?]]]
  end.

(** Build a bound from the numerical induction hypotheses before asking the
    arithmetic solver to compare source sizes. *)
Ltac derive_depth :=
  first [match goal with H : ?x <= 3*?s |- ?x <= _ => exact H end
  | match goal with H : ?x <= ?y |- ?x <= _ =>
      eapply Nat.le_trans; [exact H | derive_depth] end
  | apply Nat.add_le_mono; derive_depth
  | apply Nat.max_le_compat; derive_depth
  | apply le_n_S; derive_depth
  | apply Nat.le_refl].

Theorem compiler_depth :
  (forall n G (d : @wf n G), context_depth (compile_context d) (3*context_size d)) /\
  (forall n G t A (d : @typ n G t A), typing_depth (compile_typing d) (3*typing_size d)) /\
  (forall n G t u A (d : @equal n G t u A), equality_depth (compile_equal d) (3*equality_size d)).
Proof.
  apply certificate_induction; intros.
  all: cbn [compile_context compile_typing compile_equal]; unpack_depth.
  all: repeat match goal with
  | P : TypedPacket _ _ _ |- _ => destruct P
  | P : EqualityPacket _ _ _ _ |- _ => destruct P
  end.
  all: cbv beta iota zeta delta [fst snd] in *.
  all: try match goal with H : context_depth (compile_context ?w) _
      |- context [compile_context ?w ?i] =>
    pose proof (H i) as Hlookup; destruct (compile_context w i) as [a0 p]
  end.
  all: try solve [unfold context_depth; intro i; inversion i].
  all: try solve [eapply context_mono;
    [eapply extension_depth; eassumption | source_arithmetic]].
  all: try match goal with |- context [product_parts ?p] =>
    pose proof (parts_depth _ _ _ _ _ p) as Hparts;
    destruct (product_parts p) as [a0 [b0 [pA pB]]]; cbn [projT2 snd] in Hparts
  end.
  all: cbn [typing_depth equality_depth fst snd term_certificate classifier_certificate
    left_certificate right_certificate equality_classifier].
  all: repeat split.
  all: try solve [eapply context_mono; [eassumption | source_arithmetic]].
  all: cbv beta iota zeta delta [fst snd term_certificate classifier_certificate
    left_certificate right_certificate equality_classifier] in *.
  all: cbn [product_certificate lambda_certificate application_certificate conversion_certificate
    sort_certificate variable_certificate raw height].
  all: try match goal with
  | |- context [height (raw (substitution_certificate ?p ?q))] =>
    let HS := fresh "HS" in pose proof (substitution_depth _ _ _ _ _ _ p q) as HS
  end.
  all: try match goal with
  | |- context [height (raw (binder_certificate ?p ?e ?HE ?q))] =>
    let HS := fresh "HS" in pose proof (binder_depth _ _ _ _ _ _ _ p e HE q) as HS
  end.
  all: cbn [product_certificate lambda_certificate application_certificate conversion_certificate
    sort_certificate variable_certificate raw height projT2] in *.
  all: eapply Nat.le_trans; [derive_depth | source_arithmetic].
Qed.

Corollary compiled_depth n G t A (d : @typ n G t A) :
  height (compile d) <= 3*typing_size d.
Proof. exact (proj1 (proj2 (proj1 (proj2 compiler_depth) _ _ _ _ d))). Qed.

End ExplicitCompilerDepth.
Print Assumptions ExplicitCompilerDepth.compiler_depth.
Print Assumptions ExplicitCompilerDepth.compiled_depth.
