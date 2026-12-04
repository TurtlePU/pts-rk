(** Capture-avoiding substitution of genuine H derivations.
    Separation remains the explicit syntactic first-order scheme. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From Hw Require Import Syntax Hilbert Theories.
Set Implicit Arguments.

Lemma h_subst_shift_term sigma t :
  subst_term (up_subst sigma) (ren_term S t) = ren_term S (subst_term sigma t).
Proof.
  rewrite subst_term_ren, ren_term_subst. apply subst_term_ext.
  intro n. reflexivity.
Qed.

Lemma h_subst_shift sigma p :
  subst (up_subst sigma) (ren S p) = ren S (subst sigma p).
Proof.
  rewrite subst_ren, ren_subst. apply subst_ext. intro n. reflexivity.
Qed.

Lemma h_subst_shift2_term sigma t :
  subst_term (up_subst (up_subst sigma)) (ren_term (fun n => S (S n)) t) =
  ren_term (fun n => S (S n)) (subst_term sigma t).
Proof.
  rewrite subst_term_ren, ren_term_subst. apply subst_term_ext. intro n.
  cbn [up_subst]. rewrite ren_term_comp. reflexivity.
Qed.

Lemma h_subst_separation_predicate sigma p :
  subst (up_subst (up_subst sigma)) (ren (up_ren S) p) =
  ren (up_ren S) (subst (up_subst sigma) p).
Proof.
  rewrite subst_ren, ren_subst. apply subst_ext. intros [|n]; cbn [up_ren up_subst].
  - reflexivity.
  - rewrite !ren_term_comp. apply ren_term_ext. intro x. reflexivity.
Qed.

Lemma h_subst_subset sigma a b :
  subst sigma (subset a b) = subset (subst_term sigma a) (subst_term sigma b).
Proof.
  unfold subset, mem. cbn [subst subst_term up_subst].
  now rewrite !h_subst_shift_term.
Qed.

Lemma h_subst_extensionality sigma a b :
  subst sigma (extensionality_formula a b) =
  extensionality_formula (subst_term sigma a) (subst_term sigma b).
Proof.
  unfold extensionality_formula, Iff, And, mem.
  cbn [subst subst_term up_subst]. now rewrite !h_subst_shift_term.
Qed.

Lemma h_subst_separation sigma a p :
  subst sigma (separation_formula a p) =
  separation_formula (subst_term sigma a) (subst (up_subst sigma) p).
Proof.
  unfold separation_formula, Ex, Iff, And, mem.
  cbn [subst subst_term up_subst].
  now rewrite !h_subst_shift2_term, !h_subst_separation_predicate.
Qed.

Lemma h_subst_hierarchy sigma a b :
  subst sigma (hierarchy_formula a b) =
  hierarchy_formula (subst_term sigma a) (subst_term sigma b).
Proof.
  unfold hierarchy_formula, Iff, And, Ex, mem, vh.
  cbn [subst subst_term up_subst].
  now rewrite !h_subst_subset, !h_subst_shift_term.
Qed.

Definition h_substitute_tag (sigma : nat -> term) (tag : axiom_tag) : axiom_tag :=
  match tag with
  | LK p q => LK (subst sigma p) (subst sigma q)
  | LS p q r => LS (subst sigma p) (subst sigma q) (subst sigma r)
  | LC p q => LC (subst sigma p) (subst sigma q)
  | LAllDist p q => LAllDist (subst (up_subst sigma) p) (subst (up_subst sigma) q)
  | LVacuous p => LVacuous (subst sigma p)
  | LInstantiate p t => LInstantiate (subst (up_subst sigma) p) (subst_term sigma t)
  | LEqRefl t => LEqRefl (subst_term sigma t)
  | LEqEuclid a b c => LEqEuclid (subst_term sigma a) (subst_term sigma b) (subst_term sigma c)
  | LFn1 f a b => LFn1 f (subst_term sigma a) (subst_term sigma b)
  | LFn2 f a b c d => LFn2 f (subst_term sigma a) (subst_term sigma b)
      (subst_term sigma c) (subst_term sigma d)
  | LRel1 r a b => LRel1 r (subst_term sigma a) (subst_term sigma b)
  | LRel2 r a b c d => LRel2 r (subst_term sigma a) (subst_term sigma b)
      (subst_term sigma c) (subst_term sigma d)
  | LRel3 r a b c d e f => LRel3 r (subst_term sigma a) (subst_term sigma b)
      (subst_term sigma c) (subst_term sigma d) (subst_term sigma e) (subst_term sigma f)
  | HExt a b => HExt (subst_term sigma a) (subst_term sigma b)
  | HSep a p => HSep (subst_term sigma a) (subst (up_subst sigma) p)
  | HV a b => HV (subst_term sigma a) (subst_term sigma b)
  | tag => tag
  end.

Lemma h_raw_axiom_substitution sigma tag p :
  raw_axiom TH tag = Some p ->
  raw_axiom TH (h_substitute_tag sigma tag) = Some (subst sigma p).
Proof.
  destruct tag; cbn [raw_axiom h_substitute_tag is_h is_ea is_hfinite guard];
    intro H; try discriminate; inversion H; subst p;
    try reflexivity.
  - cbn [subst]. now rewrite h_subst_shift.
  - cbn [subst]. now rewrite subst_subst0.
  - now rewrite h_subst_extensionality.
  - now rewrite h_subst_separation.
  - now rewrite h_subst_hierarchy.
Qed.

Theorem h_axiom_substitution sigma tag p :
  (forall n, term_wf TH (sigma n) = true) ->
  axiom_formula TH tag = Some p ->
  axiom_formula TH (h_substitute_tag sigma tag) = Some (subst sigma p).
Proof.
  intros Hsigma H.
  unfold axiom_formula in H |- *.
  destruct (raw_axiom TH tag) as [q|] eqn:E; [|discriminate].
  apply guard_some in H as [Hq Eqp]. subst q.
  rewrite (@h_raw_axiom_substitution sigma tag p E).
  unfold guard. now rewrite (@formula_wf_subst TH sigma p Hsigma Hq).
Qed.

Lemma h_substitution_language_up sigma :
  (forall n, term_wf TH (sigma n) = true) ->
  forall n, term_wf TH (up_subst sigma n) = true.
Proof.
  intros H [|n]; cbn [up_subst]; [reflexivity|].
  now rewrite term_wf_ren.
Qed.

Theorem h_provable_substitution p :
  Provable TH p -> forall sigma,
  (forall n, term_wf TH (sigma n) = true) -> Provable TH (subst sigma p).
Proof.
  intro H. induction H as [tag p Hax|p q Hp IHp Hpq IHpq|p Hp IH]; intros sigma Hsigma.
  - exact (D_Ax (h_substitute_tag sigma tag)
      (@h_axiom_substitution sigma tag p Hsigma Hax)).
  - cbn [subst]. eapply D_MP; [apply IHp|apply IHpq]; exact Hsigma.
  - cbn [subst]. apply D_Gen. apply IH. now apply h_substitution_language_up.
Qed.

Theorem h_provable_renaming p rho :
  Provable TH p -> Provable TH (ren rho p).
Proof.
  intro H. rewrite ren_as_subst.
  apply h_provable_substitution; [exact H|]. intro n. reflexivity.
Qed.

Print Assumptions h_axiom_substitution.
Print Assumptions h_provable_substitution.
Print Assumptions h_provable_renaming.
