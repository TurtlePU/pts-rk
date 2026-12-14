(** Capture-avoiding substitution of actual EA Hilbert derivations.
    The induction predicate is substituted beneath its distinguished variable,
    and the original canonical Delta0 guard is preserved. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From Hw Require Import Syntax Hilbert Theories TraceFormulas.
Set Implicit Arguments.

Lemma ea_subst_shift sigma p :
  subst (up_subst sigma) (ren S p) = ren S (subst sigma p).
Proof.
  rewrite subst_ren, ren_subst. apply subst_ext. intro n. reflexivity.
Qed.

Lemma ea_subst_successor sigma p :
  subst (up_subst sigma) (subst succ_subst p) =
  subst succ_subst (subst (up_subst sigma) p).
Proof.
  rewrite !subst_comp. apply subst_ext. intros [|n];
    cbn [up_subst succ_subst subst_term succ].
  - reflexivity.
  - rewrite subst_term_ren. apply ren_term_as_subst.
Qed.

Theorem ea_subst_induction sigma p :
  subst sigma (induction_formula p) =
  induction_formula (subst (up_subst sigma) p).
Proof.
  unfold induction_formula, And. cbn [subst].
  rewrite subst_subst0, ea_subst_successor. reflexivity.
Qed.

Lemma ea_substitution_language_up sigma :
  (forall n, term_wf TEA (sigma n) = true) ->
  forall n, term_wf TEA (up_subst sigma n) = true.
Proof.
  intros H [|n]; cbn [up_subst]; [reflexivity|].
  now rewrite term_wf_ren.
Qed.

Theorem ea_delta0_substitution sigma p :
  (forall n, term_wf TEA (sigma n) = true) ->
  delta0b TEA p = true -> delta0b TEA (subst sigma p) = true.
Proof.
  intros Hsigma Hp. apply delta0b_correct in Hp as [Hw Hb].
  apply delta0b_correct. split.
  - now apply formula_wf_subst.
  - now apply bounded_subst.
Qed.

Lemma ea_base_substitution sigma i a b p :
  ea_base_formula i a b = Some p ->
  ea_base_formula i (subst_term sigma a) (subst_term sigma b) =
    Some (subst sigma p).
Proof.
  do 11 (destruct i as [|i];
    [cbn [ea_base_formula]; intro H; try discriminate;
      inversion H; subst; reflexivity|]).
  discriminate.
Qed.

Definition ea_substitute_tag (sigma : nat -> term) (tag : axiom_tag) : axiom_tag :=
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
  | EABase i a b => EABase i (subst_term sigma a) (subst_term sigma b)
  | EAInd p => EAInd (subst (up_subst sigma) p)
  | tag => tag
  end.

Theorem ea_raw_axiom_substitution sigma tag p :
  (forall n, term_wf TEA (sigma n) = true) ->
  raw_axiom TEA tag = Some p ->
  raw_axiom TEA (ea_substitute_tag sigma tag) = Some (subst sigma p).
Proof.
  intro Hsigma.
  destruct tag; cbn [raw_axiom ea_substitute_tag is_h is_ea is_hfinite guard];
    intro H; try discriminate;
    try (inversion H; subst p; reflexivity).
  - inversion H; subst p. cbn [subst]. now rewrite ea_subst_shift.
  - inversion H; subst p. cbn [subst]. now rewrite subst_subst0.
  - now apply ea_base_substitution.
  - destruct (delta0b TEA p0) eqn:Hd; [|discriminate].
    inversion H; subst p. cbn [andb].
    rewrite (@ea_delta0_substitution (up_subst sigma) p0
      (@ea_substitution_language_up sigma Hsigma) Hd).
    now rewrite ea_subst_induction.
Qed.

Theorem ea_axiom_substitution sigma tag p :
  (forall n, term_wf TEA (sigma n) = true) ->
  axiom_formula TEA tag = Some p ->
  axiom_formula TEA (ea_substitute_tag sigma tag) = Some (subst sigma p).
Proof.
  intros Hsigma H. unfold axiom_formula in H |- *.
  destruct (raw_axiom TEA tag) as [q|] eqn:E; [|discriminate].
  apply guard_some in H as [Hq Eqp]. subst q.
  rewrite (@ea_raw_axiom_substitution sigma tag p Hsigma E).
  unfold guard. now rewrite (@formula_wf_subst TEA sigma p Hsigma Hq).
Qed.

Theorem ea_provable_substitution p :
  Provable TEA p -> forall sigma,
  (forall n, term_wf TEA (sigma n) = true) -> Provable TEA (subst sigma p).
Proof.
  intro H. induction H as [tag p Hax|p q Hp IHp Hpq IHpq|p Hp IH];
    intros sigma Hsigma.
  - exact (D_Ax (ea_substitute_tag sigma tag)
      (@ea_axiom_substitution sigma tag p Hsigma Hax)).
  - cbn [subst]. eapply D_MP; [apply IHp|apply IHpq]; exact Hsigma.
  - cbn [subst]. apply D_Gen. apply IH. now apply ea_substitution_language_up.
Qed.

Theorem ea_provable_renaming p rho :
  Provable TEA p -> Provable TEA (ren rho p).
Proof.
  intro H. rewrite ren_as_subst.
  apply ea_provable_substitution; [exact H|]. intro n. reflexivity.
Qed.

Print Assumptions ea_subst_induction.
Print Assumptions ea_delta0_substitution.
Print Assumptions ea_axiom_substitution.
Print Assumptions ea_provable_substitution.
Print Assumptions ea_provable_renaming.
