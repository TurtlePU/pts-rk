(** The pinned fragment calculus compiles to the unchanged H Hilbert system.
    Completeness below is a proved theorem with an explicit logical-stability
    argument, never a new theory axiom. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories LogicalCertificates
  PropositionalSeeds HilbertContext FOLBridgeSyntax.
From FOL.Completeness Require Import TarskiCompleteness.
Import ListNotations.
Set Implicit Arguments.
Set Printing Depth 10.

Theorem h_provable_identity p : HTheory.formula_wf HTheory.TH p = true ->
  HTheory.Provable HTheory.TH (HSyntax.Imp p p).
Proof. intro H. eapply HTheory.object_checker_sound. now apply check_logical_identity. Qed.

Theorem h_provable_compose p q r :
  HTheory.Provable HTheory.TH (HSyntax.Imp p q) ->
  HTheory.Provable HTheory.TH (HSyntax.Imp q r) ->
  HTheory.Provable HTheory.TH (HSyntax.Imp p r).
Proof.
  intros H1 H2. apply h_context_empty_provable.
  eapply h_context_compose; apply HC_theorem; eassumption.
Qed.

Theorem h_provable_imp_mono p p' q q' :
  HTheory.Provable HTheory.TH (HSyntax.Imp p' p) ->
  HTheory.Provable HTheory.TH (HSyntax.Imp q q') ->
  HTheory.Provable HTheory.TH (HSyntax.Imp (HSyntax.Imp p q) (HSyntax.Imp p' q')).
Proof.
  intros Hpp Hqq. pose proof (HTheory.provable_language Hpp) as Hwp.
  pose proof (HTheory.provable_language Hqq) as Hwq.
  cbn in Hwp, Hwq. apply andb_true_iff in Hwp as [Hp' Hp].
  apply andb_true_iff in Hwq as [Hq Hq'].
  assert (Hpq : HTheory.formula_wf HTheory.TH (HSyntax.Imp p q) = true)
    by (cbn; now rewrite Hp, Hq).
  apply h_context_empty_provable. apply h_context_deduction; [exact Hpq|].
  apply h_context_deduction; [exact Hp'|].
  eapply HC_mp; [apply HC_theorem; exact Hqq|].
  eapply HC_mp; [apply HC_assumption; [simpl; auto|exact Hpq]|].
  eapply HC_mp; [apply HC_theorem; exact Hpp|].
  apply HC_assumption; [simpl; auto|exact Hp'].
Qed.

Theorem h_provable_all_mono p q :
  HTheory.Provable HTheory.TH (HSyntax.Imp p q) ->
  HTheory.Provable HTheory.TH (HSyntax.Imp (HSyntax.All p) (HSyntax.All q)).
Proof.
  intro H. apply h_context_empty_provable. apply h_context_all_map.
  now apply HC_theorem.
Qed.

Theorem h_normalize_equivalent p : HTheory.formula_wf HTheory.TH p = true ->
  HTheory.Provable HTheory.TH (HSyntax.Imp p (h_normalize p)) /\
  HTheory.Provable HTheory.TH (HSyntax.Imp (h_normalize p) p).
Proof.
  induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    intro Hw; cbn [h_normalize]; try (split; now apply h_provable_identity).
  - cbn in Hw. apply andb_true_iff in Hw as [Hp Hq].
    destruct (IHp Hp) as [Hpf Hpb], (IHq Hq) as [Hqf Hqb].
    split; apply h_provable_imp_mono; assumption.
  - cbn in Hw. destruct (IHp Hw) as [Hpf Hpb].
    assert (Hff : HTheory.Provable HTheory.TH (HSyntax.Imp h_fol_false h_fol_false))
      by (apply h_provable_identity; reflexivity).
    split.
    + eapply h_provable_compose; [now apply provable_not_imfalse|].
      now apply h_provable_imp_mono.
    + eapply h_provable_compose; [|now apply provable_imfalse_not].
      now apply h_provable_imp_mono.
  - cbn in Hw. destruct (IHp Hw) as [Hf Hb]. split;
      now apply h_provable_all_mono.
Qed.

Theorem h_decode_encode_equivalent p : HTheory.formula_wf HTheory.TH p = true ->
  HTheory.Provable HTheory.TH (HSyntax.Imp p (h_decode (h_encode p))) /\
  HTheory.Provable HTheory.TH (HSyntax.Imp (h_decode (h_encode p)) p).
Proof. intro Hw. rewrite (h_decode_encode Hw). now apply h_normalize_equivalent. Qed.

Theorem h_fragment_context_compile {ff mode} A p :
  @FragmentND.prv h_fol_functions h_fol_predicates ff mode A p ->
  h_context_derives (List.map h_decode A) (h_decode p).
Proof.
  intro H. induction H; cbn [h_decode] in *.
  - apply h_context_deduction; [apply h_decode_language|exact IHprv].
  - eapply HC_mp; eassumption.
  - apply HC_generalize. rewrite !List.map_map in IHprv |- *.
    assert (E : List.map (fun x => h_decode (Core.subst_form (fun n => Core.var (S n)) x)) A =
        List.map (fun x => HSyntax.ren S (h_decode x)) A).
    { apply List.map_ext. apply h_decode_shift. }
    rewrite <- E. exact IHprv.
  - rewrite h_decode_subst0. eapply h_context_all_elim;
      [exact IHprv|apply h_decode_term_language].
  - eapply HC_mp; [apply HC_theorem; apply provable_explosion;
      apply h_decode_language|exact IHprv].
  - apply HC_assumption; [now apply List.in_map|apply h_decode_language].
  - apply HC_theorem. apply provable_peirce; apply h_decode_language.
Qed.

Theorem h_fragment_theory_compile (T : h_fol_formula -> Prop) p :
  (forall q, T q -> Bounded.closed q /\ HTheory.Provable HTheory.TH (h_decode q)) ->
  @FragmentND.tprv h_fol_functions h_fol_predicates Core.falsity_on Core.class T p ->
  HTheory.Provable HTheory.TH (h_decode p).
Proof.
  intros HT [A [HA Hp]]. eapply h_context_closed_cut.
  - exact (@h_fragment_context_compile Core.falsity_on Core.class A p Hp).
  - intros q Hq. apply List.in_map_iff in Hq as [r [E Hr]]. subst q.
    destruct (HT r (HA r Hr)) as [Hclosed Hprovable].
    split; [now apply h_decode_closed|exact Hprovable].
Qed.

Print Assumptions h_normalize_equivalent.
Print Assumptions h_fragment_context_compile.
Print Assumptions h_fragment_theory_compile.

Definition h_fol_function_dec (x y : unit) : Dec.dec (x = y).
Proof. unfold Dec.dec. decide equality. Defined.
Definition h_fol_predicate_dec (x y : bool) : Dec.dec (x = y).
Proof. unfold Dec.dec. decide equality. Defined.

Theorem h_fragment_semantic_completeness
    (classical : forall P : Prop, ~ ~ P -> P)
    (T : h_fol_formula -> Prop) p :
  (forall q, T q -> Bounded.closed q /\ HTheory.Provable HTheory.TH (h_decode q)) ->
  Bounded.closed p -> FragmentCore.valid_theory T p ->
  HTheory.Provable HTheory.TH (h_decode p).
Proof.
  intros HT Hclosed Hvalid. apply h_fragment_theory_compile with T; [exact HT|].
  eapply (@completeness_standard_stability h_fol_functions h_fol_predicates
    h_fol_function_dec h_fol_predicate_dec
    EnumerabilityFacts.unit_enum EnumerabilityFacts.enumerator__T_unit
    EnumerabilityFacts.bool_enum EnumerabilityFacts.enumerator__T_bool T p).
  - intros q Hq. exact (proj1 (HT q Hq)).
  - exact Hclosed.
  - unfold stable. apply classical.
  - exact Hvalid.
Qed.

Print Assumptions h_fragment_semantic_completeness.
