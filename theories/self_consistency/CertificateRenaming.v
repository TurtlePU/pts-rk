(** Executable renaming of the original six-rule certificates, including
    their raw conversion witnesses. No typing search or normalization is
    performed. Every lambda annotation and conversion field is retained. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy.

Module CertificateRenaming.
Import NativeProofCodes.NativeProofCodes.

Fixpoint rename_step {n} (p : StepCode n) {m} (f : Fin n -> Fin m) : StepCode m :=
  match p in StepCode k return (Fin k -> Fin m) -> StepCode m with
  | Contract A t u => fun f => Contract (rename f A) (rename (weak f) t) (rename f u)
  | PiLeft p B => fun f => PiLeft (rename_step p f) (rename (weak f) B)
  | PiRight A p => fun f => PiRight (rename f A) (rename_step p (weak f))
  | LamLeft p t => fun f => LamLeft (rename_step p f) (rename (weak f) t)
  | LamRight A p => fun f => LamRight (rename f A) (rename_step p (weak f))
  | AppLeft p u => fun f => AppLeft (rename_step p f) (rename f u)
  | AppRight t p => fun f => AppRight (rename f t) (rename_step p f)
  end f.

Lemma rename_step_source n (p : StepCode n) m f :
  step_source (rename_step p f) = @rename nat n m f (step_source p).
Proof. revert m f; induction p; intros; cbn; f_equal; auto. Qed.
Lemma rename_step_target n (p : StepCode n) m f :
  step_target (rename_step p f) = @rename nat n m f (step_target p).
Proof. revert m f; induction p; intros; cbn; try rewrite rename_subst; f_equal; auto. Qed.

Fixpoint rename_equality {n} (p : EqualityCode n) {m} (f : Fin n -> Fin m) : EqualityCode m :=
  match p with
  | Refl t => Refl (rename f t)
  | Reduce p => Reduce (rename_step p f)
  | Symmetry p => Symmetry (rename_equality p f)
  | Transitivity p q => Transitivity (rename_equality p f) (rename_equality q f)
  end.

Lemma rename_equality_endpoints n (p : EqualityCode n) m f :
  equality_source (rename_equality p f) = @rename nat n m f (equality_source p) /\
  equality_target (rename_equality p f) = rename f (equality_target p).
Proof.
  induction p; cbn; try tauto.
  - split; [apply rename_step_source | apply rename_step_target].
Qed.

Lemma rename_equality_checked n (p : EqualityCode n) m f :
  equality_check p = true -> equality_check (@rename_equality n p m f) = true.
Proof.
  induction p; cbn; intro H; auto.
  repeat rewrite andb_true_iff in *; destruct H as [[HP HQ] E].
  repeat split; auto.
  apply term_eqb_correct in E; apply term_eqb_correct.
  rewrite (proj2 (rename_equality_endpoints _ p1 _ _)),
    (proj1 (rename_equality_endpoints _ p2 _ _)), E; reflexivity.
Qed.

Fixpoint rename_certificate {n} (p : Certificate n) {m} (f : Fin n -> Fin m) : Certificate m :=
  match p in Certificate k return (Fin k -> Fin m) -> Certificate m with
  | SortRule a => fun f => SortRule a
  | VariableRule i A => fun f => VariableRule (f i) (rename f A)
  | ProductRule A B a b p q => fun f => ProductRule (rename f A) (rename (weak f) B) a b
      (rename_certificate p f) (rename_certificate q (weak f))
  | AbstractionRule A t B a p q => fun f => AbstractionRule (rename f A) (rename (weak f) t)
      (rename (weak f) B) a (rename_certificate p f) (rename_certificate q (weak f))
  | ApplicationRule t u A B p q => fun f => ApplicationRule (rename f t) (rename f u)
      (rename f A) (rename (weak f) B) (rename_certificate p f) (rename_certificate q f)
  | ConversionRule t A B a p q e => fun f => ConversionRule (rename f t) (rename f A)
      (rename f B) a (rename_certificate p f) (rename_certificate q f) (rename_equality e f)
  end f.

Lemma rename_certificate_subject n (p : Certificate n) m f :
  subject (rename_certificate p f) = @rename nat n m f (subject p).
Proof. destruct p; reflexivity. Qed.
Lemma rename_certificate_type n (p : Certificate n) m f :
  type (rename_certificate p f) = @rename nat n m f (type p).
Proof. destruct p; cbn; try reflexivity; symmetry; apply rename_subst. Qed.

Lemma rename_matches n (p : Certificate n) t A m f : matchesb p t A = true ->
  matchesb (@rename_certificate n p m f) (rename f t) (rename f A) = true.
Proof.
  rewrite !matchesb_correct; intros [ET EA]; split;
    rewrite ?rename_certificate_subject, ?rename_certificate_type; congruence.
Qed.

Definition lookup_renaming {n m} (G : Ctx nat n) (D : Ctx nat m) f :=
  forall i, D !! f i = rename f (G !! i).

Lemma rename_shift n m (f : Fin n -> Fin m) (A : Term nat n) :
  rename (weak f) (shift A) = shift (rename f A).
Proof. unfold shift; rewrite !rename_comp; reflexivity. Qed.

Lemma lookup_renaming_lift n m G D (f : Fin n -> Fin m) A :
  lookup_renaming G D f -> lookup_renaming (G & A) (D & rename f A) (weak f).
Proof.
  intros H i; dependent elimination i as [fzero | fsucc j].
  - change (shift (rename f A) = rename (weak f) (shift A)).
    symmetry; apply rename_shift.
  - change (shift (D !! f j) = rename (weak f) (shift (G !! j))).
    rewrite H, rename_shift; reflexivity.
Qed.

Theorem rename_certificate_checked n (p : Certificate n) : forall G m D f,
  check G p = true -> lookup_renaming G D f ->
  check D (@rename_certificate n p m f) = true.
Proof.
  induction p; intros G m D rho HP HF; cbn [check rename_certificate] in *.
  - reflexivity.
  - apply term_eqb_correct in HP; apply term_eqb_correct; rewrite HF, HP; reflexivity.
  - repeat rewrite andb_true_iff in *; destruct HP as [[[HP HQ] EP] EQ].
    repeat split; try (eapply IHp1; eassumption).
    + eapply IHp2; [exact HQ | apply lookup_renaming_lift; exact HF].
    + exact (rename_matches _ _ _ _ _ rho EP).
    + exact (rename_matches _ _ _ _ _ (weak rho) EQ).
  - repeat rewrite andb_true_iff in *; destruct HP as [[[HP HQ] EP] EQ].
    repeat split; try (eapply IHp1; eassumption).
    + eapply IHp2; [exact HQ | apply lookup_renaming_lift; exact HF].
    + exact (rename_matches _ _ _ _ _ rho EP).
    + exact (rename_matches _ _ _ _ _ (weak rho) EQ).
  - repeat rewrite andb_true_iff in *; destruct HP as [[[HP HQ] EP] EQ].
    repeat split; try (eapply IHp1; eassumption); try (eapply IHp2; eassumption).
    + exact (rename_matches _ _ _ _ _ rho EP).
    + exact (rename_matches _ _ _ _ _ rho EQ).
  - repeat rewrite andb_true_iff in *; destruct HP as [[[[[[HP HQ] EP] EQ] HE] ES] ET].
    repeat split; try (eapply IHp1; eassumption); try (eapply IHp2; eassumption).
    + exact (rename_matches _ _ _ _ _ rho EP).
    + exact (rename_matches _ _ _ _ _ rho EQ).
    + apply rename_equality_checked; exact HE.
    + apply term_eqb_correct in ES; apply term_eqb_correct.
      rewrite (proj1 (rename_equality_endpoints _ _ _ _)), ES; reflexivity.
    + apply term_eqb_correct in ET; apply term_eqb_correct.
      rewrite (proj2 (rename_equality_endpoints _ _ _ _)), ET; reflexivity.
Qed.

Theorem weaken_certificate n (p : Certificate n) G A : check G p = true ->
  check (G & A) (rename_certificate p fsucc) = true.
Proof. intro H; eapply rename_certificate_checked; [exact H|]; intro i; reflexivity. Qed.

End CertificateRenaming.
Print Assumptions CertificateRenaming.rename_certificate_checked.
Print Assumptions CertificateRenaming.weaken_certificate.
