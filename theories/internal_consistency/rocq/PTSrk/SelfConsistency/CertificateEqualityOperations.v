(** Raw conversion evidence for congruence and pointwise equal substitution.
    These operations build finite EqualityCode trees; they do not appeal to
    an existential conversion-completeness theorem. *)
From Stdlib Require Import Bool.Bool.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateRenaming ExplicitJudgments.

Module CertificateEqualityOperations.
Import NativeProofCodes.NativeProofCodes CertificateRenaming.CertificateRenaming.

Definition witnessed {n} (e : EqualityCode n) t u :=
  equality_check e = true /\ equality_source e = t /\ equality_target e = u.

Fixpoint lift_equality {n m} (F : Term nat n -> Term nat m)
  (S : StepCode n -> StepCode m) (e : EqualityCode n) : EqualityCode m :=
  match e with
  | Refl t => Refl (F t) | Reduce p => Reduce (S p)
  | Symmetry p => Symmetry (lift_equality F S p)
  | Transitivity p q => Transitivity (lift_equality F S p) (lift_equality F S q)
  end.

Lemma lift_equality_endpoints n m F S (e : EqualityCode n) :
  (forall p, step_source (S p) = F (step_source p)) ->
  (forall p, step_target (S p) = F (step_target p)) ->
  equality_source (@lift_equality n m F S e) = F (equality_source e) /\
  equality_target (lift_equality F S e) = F (equality_target e).
Proof. intros HS HT; induction e; cbn; intuition. Qed.
Lemma lift_equality_checked n m F S (e : EqualityCode n) :
  (forall p, step_source (S p) = F (step_source p)) ->
  (forall p, step_target (S p) = F (step_target p)) ->
  equality_check e = true -> equality_check (@lift_equality n m F S e) = true.
Proof.
  intros HS HT; induction e; cbn; intro H; auto.
  repeat rewrite andb_true_iff in *; destruct H as [[HP HQ] E]; repeat split; auto.
  apply term_eqb_correct in E; apply term_eqb_correct.
  rewrite (proj2 (lift_equality_endpoints _ _ _ _ e1 HS HT)),
    (proj1 (lift_equality_endpoints _ _ _ _ e2 HS HT)), E; reflexivity.
Qed.
Lemma lift_witnessed n m F S (e : EqualityCode n) t u :
  (forall p, step_source (S p) = F (step_source p)) ->
  (forall p, step_target (S p) = F (step_target p)) ->
  witnessed e t u -> witnessed (@lift_equality n m F S e) (F t) (F u).
Proof.
  intros HS HT [HC [ES ET]]; split; [apply lift_equality_checked; assumption|].
  rewrite <- ES, <- ET; apply lift_equality_endpoints; assumption.
Qed.
Lemma trans_witnessed n (p q : EqualityCode n) t u v :
  witnessed p t u -> witnessed q u v -> witnessed (Transitivity p q) t v.
Proof.
  intros [HP [SP TP]] [HQ [SQ TQ]]; unfold witnessed; cbn.
  rewrite HP,HQ,TP,SQ; split; [apply term_eqb_correct; reflexivity|]; auto.
Qed.
Lemma symmetry_witnessed n (p : EqualityCode n) t u :
  witnessed p t u -> witnessed (Symmetry p) u t.
Proof. unfold witnessed; cbn; tauto. Qed.

Definition eq_product {n} (e : EqualityCode n) (f : EqualityCode (S n)) :=
  Transitivity
    (lift_equality (fun A => Π A (equality_source f)) (fun p => PiLeft p (equality_source f)) e)
    (lift_equality (Π (equality_target e)) (PiRight (equality_target e)) f).
Definition eq_lambda {n} (e : EqualityCode n) (f : EqualityCode (S n)) :=
  Transitivity
    (lift_equality (fun A => lam A (equality_source f)) (fun p => LamLeft p (equality_source f)) e)
    (lift_equality (lam (equality_target e)) (LamRight (equality_target e)) f).
Definition eq_application {n} (e f : EqualityCode n) :=
  Transitivity
    (lift_equality (fun t => app t (equality_source f)) (fun p => AppLeft p (equality_source f)) e)
    (lift_equality (app (equality_target e)) (AppRight (equality_target e)) f).

Lemma product_witnessed n (e : EqualityCode n) f A A' B B' :
  witnessed e A A' -> witnessed f B B' -> witnessed (eq_product e f) (Π A B) (Π A' B').
Proof.
  intros HE HF; unfold eq_product.
  rewrite (proj1 (proj2 HF)), (proj2 (proj2 HE)).
  eapply trans_witnessed with (u := Π A' B).
  - exact (lift_witnessed n n (fun x => Π x B) (fun p => PiLeft p B) e A A' (fun _ => eq_refl) (fun _ => eq_refl) HE).
  - exact (lift_witnessed (S n) n (Π A') (PiRight A') f B B' (fun _ => eq_refl) (fun _ => eq_refl) HF).
Qed.
Lemma lambda_witnessed n (e : EqualityCode n) f A A' t t' :
  witnessed e A A' -> witnessed f t t' -> witnessed (eq_lambda e f) (lam A t) (lam A' t').
Proof.
  intros HE HF; unfold eq_lambda.
  rewrite (proj1 (proj2 HF)), (proj2 (proj2 HE)).
  eapply trans_witnessed with (u := lam A' t).
  - exact (lift_witnessed n n (fun x => lam x t) (fun p => LamLeft p t) e A A' (fun _ => eq_refl) (fun _ => eq_refl) HE).
  - exact (lift_witnessed (S n) n (lam A') (LamRight A') f t t' (fun _ => eq_refl) (fun _ => eq_refl) HF).
Qed.
Lemma application_witnessed n (e f : EqualityCode n) t t' u u' :
  witnessed e t t' -> witnessed f u u' -> witnessed (eq_application e f) (app t u) (app t' u').
Proof.
  intros HE HF; unfold eq_application.
  rewrite (proj1 (proj2 HF)), (proj2 (proj2 HE)).
  eapply trans_witnessed with (u := app t' u).
  - exact (lift_witnessed n n (fun x => app x u) (fun p => AppLeft p u) e t t' (fun _ => eq_refl) (fun _ => eq_refl) HE).
  - exact (lift_witnessed n n (app t') (AppRight t') f u u' (fun _ => eq_refl) (fun _ => eq_refl) HF).
Qed.

Definition lift_equalities {n m} (es : Fin n -> EqualityCode m) : Fin (S n) -> EqualityCode (S m) :=
  fin_match (Refl (var fzero)) (fun i => rename_equality (es i) fsucc).
Fixpoint equal_replacements {n} (t : Term nat n) {m} (es : Fin n -> EqualityCode m) : EqualityCode m :=
  match t with
  | 𝓤 a => Refl (𝓤 a) | var i => es i
  | Π A B => eq_product (equal_replacements A es) (equal_replacements B (lift_equalities es))
  | lam A b => eq_lambda (equal_replacements A es) (equal_replacements b (lift_equalities es))
  | app f u => eq_application (equal_replacements f es) (equal_replacements u es)
  end.
Lemma lifted_equalities_witnessed n m (es : Fin n -> EqualityCode m) s r :
  (forall i, witnessed (es i) (s i) (r i)) ->
  forall i, witnessed (lift_equalities es i) (transpose s i) (transpose r i).
Proof.
  intros H i; dependent elimination i as [fzero | fsucc j].
  - repeat split; reflexivity.
  - change (witnessed (rename_equality (es j) fsucc) (shift (s j)) (shift (r j))).
    destruct (H j) as [HC [ES ET]]; split; [apply rename_equality_checked; exact HC|].
    destruct (rename_equality_endpoints _ (es j) _ fsucc) as [S T]; rewrite S,T,ES,ET; auto.
Qed.
Theorem equal_replacements_witnessed n (t : Term nat n) m es s r :
  (forall i, witnessed (es i) (s i) (r i)) ->
  witnessed (@equal_replacements n t m es) (replace s t) (replace r t).
Proof.
  revert m es s r; induction t; intros; cbn.
  - repeat split; reflexivity.
  - apply product_witnessed; auto using lifted_equalities_witnessed.
  - auto.
  - apply lambda_witnessed; auto using lifted_equalities_witnessed.
  - apply application_witnessed; auto.
Qed.

Definition equal_substitution {n} (B : Term nat (S n)) (e : EqualityCode n) :=
  equal_replacements B (fin_match e (fun i => Refl (var i))).
Theorem equal_substitution_witnessed n (B : Term nat (S n)) e u u' :
  witnessed e u u' -> witnessed (equal_substitution B e) (B ◁ u) (B ◁ u').
Proof.
  intro H; unfold equal_substitution,subst; apply equal_replacements_witnessed.
  intro i; dependent elimination i; cbn; auto; repeat split; reflexivity.
Qed.

Fixpoint compile_equality {n G t u A} (d : @ExplicitJudgments.ExplicitJudgments.equal n G t u A) : EqualityCode n :=
  match d with
  | ExplicitJudgments.ExplicitJudgments.equal_reflexive _ t _ _ => Refl t
  | ExplicitJudgments.ExplicitJudgments.equal_symmetric _ _ _ _ e => Symmetry (compile_equality e)
  | ExplicitJudgments.ExplicitJudgments.equal_transitive _ _ _ _ _ e f => Transitivity (compile_equality e) (compile_equality f)
  | ExplicitJudgments.ExplicitJudgments.equal_beta _ A _ t u _ _ _ _ _ _ => Reduce (Contract A t u)
  | ExplicitJudgments.ExplicitJudgments.equal_product _ _ _ _ _ _ _ e f => eq_product (compile_equality e) (compile_equality f)
  | ExplicitJudgments.ExplicitJudgments.equal_lambda _ _ _ _ _ _ _ _ e f _ => eq_lambda (compile_equality e) (compile_equality f)
  | ExplicitJudgments.ExplicitJudgments.equal_application _ _ _ _ _ _ _ e f => eq_application (compile_equality e) (compile_equality f)
  | ExplicitJudgments.ExplicitJudgments.equal_conversion _ _ _ _ _ _ e _ => compile_equality e
  end.
Theorem compile_equality_witnessed n G t u A (d : @ExplicitJudgments.ExplicitJudgments.equal n G t u A) :
  witnessed (compile_equality d) t u.
Proof.
  induction d; cbn [compile_equality]; eauto using symmetry_witnessed, trans_witnessed,
    product_witnessed, lambda_witnessed, application_witnessed; repeat split; reflexivity.
Qed.

End CertificateEqualityOperations.
Print Assumptions CertificateEqualityOperations.equal_replacements_witnessed.
Print Assumptions CertificateEqualityOperations.compile_equality_witnessed.
