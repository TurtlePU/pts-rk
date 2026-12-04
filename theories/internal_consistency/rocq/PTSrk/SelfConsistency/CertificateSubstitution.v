(** Executable simultaneous substitution on six-rule source certificates.
    Substituted variables carry actual checked certificates, and lifting
    preserves all annotations. This is a proof transformation, not a new
    source rule or a semantic assumption. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateRenaming.

Module CertificateSubstitution.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming.

Definition checked {n} (G : Ctx nat n) p t A := check G p = true /\ matches p t A.

Fixpoint replace_step {n} (p : StepCode n) {m} (s : Fin n -> Term nat m) : StepCode m :=
  match p in StepCode k return (Fin k -> Term nat m) -> StepCode m with
  | Contract A t u => fun s => Contract (replace s A) (replace (transpose s) t) (replace s u)
  | PiLeft p B => fun s => PiLeft (replace_step p s) (replace (transpose s) B)
  | PiRight A p => fun s => PiRight (replace s A) (replace_step p (transpose s))
  | LamLeft p t => fun s => LamLeft (replace_step p s) (replace (transpose s) t)
  | LamRight A p => fun s => LamRight (replace s A) (replace_step p (transpose s))
  | AppLeft p u => fun s => AppLeft (replace_step p s) (replace s u)
  | AppRight t p => fun s => AppRight (replace s t) (replace_step p s)
  end s.
Lemma replace_step_source n (p : StepCode n) m s :
  step_source (replace_step p s) = @replace nat n m s (step_source p).
Proof. revert m s; induction p; intros; cbn; f_equal; auto. Qed.
Lemma replace_step_target n (p : StepCode n) m s :
  step_target (replace_step p s) = @replace nat n m s (step_target p).
Proof. revert m s; induction p; intros; cbn; try rewrite replace_subst; f_equal; auto. Qed.

Fixpoint replace_equality {n} (p : EqualityCode n) {m} (s : Fin n -> Term nat m) : EqualityCode m :=
  match p with
  | Refl t => Refl (replace s t)
  | Reduce p => Reduce (replace_step p s)
  | Symmetry p => Symmetry (replace_equality p s)
  | Transitivity p q => Transitivity (replace_equality p s) (replace_equality q s)
  end.
Lemma replace_equality_endpoints n (p : EqualityCode n) m s :
  equality_source (replace_equality p s) = @replace nat n m s (equality_source p) /\
  equality_target (replace_equality p s) = replace s (equality_target p).
Proof.
  induction p; cbn; try tauto.
  split; [apply replace_step_source | apply replace_step_target].
Qed.
Lemma replace_equality_checked n (p : EqualityCode n) m s :
  equality_check p = true -> equality_check (@replace_equality n p m s) = true.
Proof.
  induction p; cbn; intro H; auto.
  repeat rewrite andb_true_iff in *; destruct H as [[HP HQ] E].
  repeat split; auto.
  apply term_eqb_correct in E; apply term_eqb_correct.
  rewrite (proj2 (replace_equality_endpoints _ p1 _ _)),
    (proj1 (replace_equality_endpoints _ p2 _ _)), E; reflexivity.
Qed.

Definition lift_certificates {n m} (s : Fin n -> Term nat m)
  (qs : Fin n -> Certificate m) A : Fin (S n) -> Certificate (S m) :=
  fin_match (VariableRule fzero (shift (replace s A)))
    (fun i => rename_certificate (qs i) fsucc).

Fixpoint replace_certificate {n} (p : Certificate n) {m}
  (s : Fin n -> Term nat m) (qs : Fin n -> Certificate m) : Certificate m :=
  match p in Certificate k return
      (Fin k -> Term nat m) -> (Fin k -> Certificate m) -> Certificate m with
  | SortRule a => fun s qs => SortRule a
  | VariableRule i A => fun s qs => qs i
  | ProductRule A B a b p q => fun s qs =>
      ProductRule (replace s A) (replace (transpose s) B) a b
        (replace_certificate p s qs) (replace_certificate q (transpose s) (lift_certificates s qs A))
  | AbstractionRule A t B a p q => fun s qs =>
      AbstractionRule (replace s A) (replace (transpose s) t) (replace (transpose s) B) a
        (replace_certificate p s qs) (replace_certificate q (transpose s) (lift_certificates s qs A))
  | ApplicationRule t u A B p q => fun s qs => ApplicationRule (replace s t) (replace s u)
      (replace s A) (replace (transpose s) B) (replace_certificate p s qs) (replace_certificate q s qs)
  | ConversionRule t A B a p q e => fun s qs => ConversionRule (replace s t) (replace s A)
      (replace s B) a (replace_certificate p s qs) (replace_certificate q s qs) (replace_equality e s)
  end s qs.

Definition certificate_substitution {n m} (G : Ctx nat n) (D : Ctx nat m) s qs :=
  forall i, checked D (qs i) (s i) (replace s (G !! i)).

Lemma replace_lift_shift n m (s : Fin n -> Term nat m) (A : Term nat n) :
  replace (transpose s) (shift A) = shift (replace s A).
Proof. unfold shift; rewrite replace_rename, rename_replace; reflexivity. Qed.

Lemma certificate_substitution_lift n m G D (s : Fin n -> Term nat m) qs A :
  certificate_substitution G D s qs ->
  certificate_substitution (G & A) (D & replace s A) (transpose s) (lift_certificates s qs A).
Proof.
  intros H i; dependent elimination i as [fzero | fsucc j].
  - change (checked (D & replace s A) (VariableRule fzero (shift (replace s A)))
      (var fzero) (replace (transpose s) (shift A))).
    rewrite replace_lift_shift; unfold checked,matches; cbn [check subject type].
    split; [apply term_eqb_correct|]; repeat split; reflexivity.
  - change (checked (D & replace s A) (rename_certificate (qs j) fsucc)
      (shift (s j)) (replace (transpose s) (shift (G !! j)))).
    rewrite replace_lift_shift; destruct (H j) as [HC [ET EA]].
    split; [apply weaken_certificate; exact HC|]. split.
    + rewrite rename_certificate_subject, ET; reflexivity.
    + rewrite rename_certificate_type, EA; reflexivity.
Qed.

Lemma checked_replace_matches n m G (p q : Certificate n) (s : Fin m -> Term nat n)
  t A u B : checked G p (replace s t) (replace s A) ->
  t = u -> A = B -> matchesb p (replace s u) (replace s B) = true.
Proof. intros [_ H] <- <-; apply matchesb_correct; exact H. Qed.

Theorem replace_certificate_checked n (p : Certificate n) : forall G m D s qs,
  check G p = true -> certificate_substitution G D s qs ->
  checked D (@replace_certificate n p m s qs) (replace s (subject p)) (replace s (type p)).
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|n A t B a p IHp q IHq|
    n t u A B p IHp q IHq|n t A B a p IHp q IHq e]; intros G m D s qs HP HS.
  - split; [reflexivity|]; split; reflexivity.
  - cbn [check] in HP; apply term_eqb_correct in HP.
    cbn [replace_certificate subject type replace]; rewrite <- HP; apply HS.
  - cbn [check] in HP; repeat rewrite andb_true_iff in HP.
    destruct HP as [[[HP HQ] EP] EQ].
    specialize (IHp G m D s qs HP HS).
    specialize (IHq (G & A) (S m) (D & replace s A) (transpose s)
      (lift_certificates s qs A) HQ (certificate_substitution_lift _ _ _ _ _ _ _ HS)).
    apply matchesb_correct in EP, EQ; destruct EP as [ET EA], EQ as [EU EB].
    destruct IHp as [CP [SP TP]], IHq as [CQ [SQ TQ]].
    split; [|split; reflexivity]. cbn [replace_certificate check]; repeat rewrite andb_true_iff.
    repeat split; try assumption; apply matchesb_correct; split;
      rewrite ?SP, ?TP, ?SQ, ?TQ, ?ET, ?EA, ?EU, ?EB; reflexivity.
  - cbn [check] in HP; repeat rewrite andb_true_iff in HP.
    destruct HP as [[[HP HQ] EP] EQ].
    specialize (IHp G m D s qs HP HS).
    specialize (IHq (G & A) (S m) (D & replace s A) (transpose s)
      (lift_certificates s qs A) HQ (certificate_substitution_lift _ _ _ _ _ _ _ HS)).
    apply matchesb_correct in EP, EQ; destruct EP as [ET EA], EQ as [EU EB].
    destruct IHp as [CP [SP TP]], IHq as [CQ [SQ TQ]].
    split; [|split; reflexivity]. cbn [replace_certificate check]; repeat rewrite andb_true_iff.
    repeat split; try assumption; apply matchesb_correct; split;
      rewrite ?SP, ?TP, ?SQ, ?TQ, ?ET, ?EA, ?EU, ?EB; reflexivity.
  - cbn [check] in HP; repeat rewrite andb_true_iff in HP.
    destruct HP as [[[HP HQ] EP] EQ].
    destruct (IHp G m D s qs HP HS) as [CP [SP TP]],
      (IHq G m D s qs HQ HS) as [CQ [SQ TQ]].
    apply matchesb_correct in EP, EQ; destruct EP as [ET EA], EQ as [EU EB].
    split; [|split; [reflexivity|cbn [replace_certificate type]; symmetry; apply replace_subst]].
    cbn [replace_certificate check]; repeat rewrite andb_true_iff.
    repeat split; try assumption; apply matchesb_correct; split;
      rewrite ?SP, ?TP, ?SQ, ?TQ, ?ET, ?EA, ?EU, ?EB; reflexivity.
  - cbn [check] in HP; repeat rewrite andb_true_iff in HP.
    destruct HP as [[[[[[HP HQ] EP] EQ] HE] ES] EE].
    destruct (IHp G m D s qs HP HS) as [CP [SP TP]],
      (IHq G m D s qs HQ HS) as [CQ [SQ TQ]].
    apply matchesb_correct in EP, EQ; destruct EP as [ET EA], EQ as [EU EB].
    split; [|split; reflexivity]. cbn [replace_certificate check]; repeat rewrite andb_true_iff.
    repeat split; try assumption.
    + apply matchesb_correct; split; rewrite ?SP, ?TP, ?ET, ?EA; reflexivity.
    + apply matchesb_correct; split; rewrite ?SQ, ?TQ, ?EU, ?EB; reflexivity.
    + apply replace_equality_checked; exact HE.
    + apply term_eqb_correct in ES; apply term_eqb_correct.
      rewrite (proj1 (replace_equality_endpoints _ _ _ _)), ES; reflexivity.
    + apply term_eqb_correct in EE; apply term_eqb_correct.
      rewrite (proj2 (replace_equality_endpoints _ _ _ _)), EE; reflexivity.
Qed.

End CertificateSubstitution.
Print Assumptions CertificateSubstitution.replace_certificate_checked.
