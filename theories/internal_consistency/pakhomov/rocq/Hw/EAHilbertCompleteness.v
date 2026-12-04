(** The pinned fragment calculus compiles to the unchanged EA Hilbert system.
    Completeness below is a proved theorem with an explicit logical-stability
    argument, never a new theory axiom. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories LogicalCertificates
  TheoryPropositionalSeeds TheoryHilbertContext EAFOLBridgeSyntax.
From FOL.Completeness Require Import TarskiCompleteness.
Import ListNotations.
Set Implicit Arguments.
Set Printing Depth 10.

Theorem ea_provable_identity p : EATheory.formula_wf EATheory.TEA p = true ->
  EATheory.Provable EATheory.TEA (EASyntax.Imp p p).
Proof. intro H. eapply EATheory.object_checker_sound. now apply check_logical_identity. Qed.

Theorem ea_provable_compose p q r :
  EATheory.Provable EATheory.TEA (EASyntax.Imp p q) ->
  EATheory.Provable EATheory.TEA (EASyntax.Imp q r) ->
  EATheory.Provable EATheory.TEA (EASyntax.Imp p r).
Proof.
  intros H1 H2. apply theory_context_empty_provable.
  eapply theory_context_compose; apply TC_theorem; eassumption.
Qed.

Theorem ea_provable_imp_mono p p' q q' :
  EATheory.Provable EATheory.TEA (EASyntax.Imp p' p) ->
  EATheory.Provable EATheory.TEA (EASyntax.Imp q q') ->
  EATheory.Provable EATheory.TEA (EASyntax.Imp (EASyntax.Imp p q) (EASyntax.Imp p' q')).
Proof.
  intros Hpp Hqq. pose proof (EATheory.provable_language Hpp) as Hwp.
  pose proof (EATheory.provable_language Hqq) as Hwq.
  cbn in Hwp, Hwq. apply andb_true_iff in Hwp as [Hp' Hp].
  apply andb_true_iff in Hwq as [Hq Hq'].
  assert (Hpq : EATheory.formula_wf EATheory.TEA (EASyntax.Imp p q) = true)
    by (cbn; now rewrite Hp, Hq).
  apply theory_context_empty_provable. apply theory_context_deduction; [exact Hpq|].
  apply theory_context_deduction; [exact Hp'|].
  eapply TC_mp; [apply TC_theorem; exact Hqq|].
  eapply TC_mp; [apply TC_assumption; [simpl; auto|exact Hpq]|].
  eapply TC_mp; [apply TC_theorem; exact Hpp|].
  apply TC_assumption; [simpl; auto|exact Hp'].
Qed.

Theorem ea_provable_all_mono p q :
  EATheory.Provable EATheory.TEA (EASyntax.Imp p q) ->
  EATheory.Provable EATheory.TEA (EASyntax.Imp (EASyntax.All p) (EASyntax.All q)).
Proof.
  intro H. apply theory_context_empty_provable. apply theory_context_all_map.
  now apply TC_theorem.
Qed.

Theorem ea_normalize_equivalent p : EATheory.formula_wf EATheory.TEA p = true ->
  EATheory.Provable EATheory.TEA (EASyntax.Imp p (ea_normalize p)) /\
  EATheory.Provable EATheory.TEA (EASyntax.Imp (ea_normalize p) p).
Proof.
  induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    intro Hw; cbn [ea_normalize]; try (split; now apply ea_provable_identity).
  - cbn in Hw. apply andb_true_iff in Hw as [Hp Hq].
    destruct (IHp Hp) as [Hpf Hpb], (IHq Hq) as [Hqf Hqb].
    split; apply ea_provable_imp_mono; assumption.
  - cbn in Hw. destruct (IHp Hw) as [Hpf Hpb].
    assert (Hff : EATheory.Provable EATheory.TEA (EASyntax.Imp ea_fol_false ea_fol_false))
      by (apply ea_provable_identity; reflexivity).
    split.
    + eapply ea_provable_compose; [now apply theory_provable_not_imfalse|].
      now apply ea_provable_imp_mono.
    + eapply ea_provable_compose; [|now apply theory_provable_imfalse_not].
      now apply ea_provable_imp_mono.
  - cbn in Hw. destruct (IHp Hw) as [Hf Hb]. split;
      now apply ea_provable_all_mono.
Qed.

Theorem ea_decode_encode_equivalent p : EATheory.formula_wf EATheory.TEA p = true ->
  EATheory.Provable EATheory.TEA (EASyntax.Imp p (ea_decode (ea_encode p))) /\
  EATheory.Provable EATheory.TEA (EASyntax.Imp (ea_decode (ea_encode p)) p).
Proof. intro Hw. rewrite (ea_decode_encode Hw). now apply ea_normalize_equivalent. Qed.

Theorem ea_fragment_context_compile {ff mode} A p :
  @FragmentND.prv ea_fol_functions ea_fol_predicates ff mode A p ->
  theory_context_derives EATheory.TEA (List.map ea_decode A) (ea_decode p).
Proof.
  intro H. induction H; cbn [ea_decode] in *.
  - apply theory_context_deduction; [apply ea_decode_language|exact IHprv].
  - eapply TC_mp; eassumption.
  - apply TC_generalize. rewrite !List.map_map in IHprv |- *.
    assert (E : List.map (fun x => ea_decode (Core.subst_form (fun n => Core.var (S n)) x)) A =
        List.map (fun x => EASyntax.ren S (ea_decode x)) A).
    { apply List.map_ext. apply ea_decode_shift. }
    rewrite <- E. exact IHprv.
  - rewrite ea_decode_subst0. eapply theory_context_all_elim;
      [exact IHprv|apply ea_decode_term_language].
  - eapply TC_mp; [apply TC_theorem; apply theory_provable_explosion;
      apply ea_decode_language|exact IHprv].
  - apply TC_assumption; [now apply List.in_map|apply ea_decode_language].
  - apply TC_theorem. apply theory_provable_peirce; apply ea_decode_language.
Qed.

Theorem ea_fragment_theory_compile (T : ea_fol_formula -> Prop) p :
  (forall q, T q -> Bounded.closed q /\ EATheory.Provable EATheory.TEA (ea_decode q)) ->
  @FragmentND.tprv ea_fol_functions ea_fol_predicates Core.falsity_on Core.class T p ->
  EATheory.Provable EATheory.TEA (ea_decode p).
Proof.
  intros HT [A [HA Hp]]. eapply theory_context_closed_cut.
  - exact (@ea_fragment_context_compile Core.falsity_on Core.class A p Hp).
  - intros q Hq. apply List.in_map_iff in Hq as [r [E Hr]]. subst q.
    destruct (HT r (HA r Hr)) as [Hclosed Hprovable].
    split; [now apply ea_decode_closed|exact Hprovable].
Qed.

Print Assumptions ea_normalize_equivalent.
Print Assumptions ea_fragment_context_compile.
Print Assumptions ea_fragment_theory_compile.

Definition ea_fol_function_dec (x y : ea_fol_symbol) : Dec.dec (x = y).
Proof. unfold Dec.dec. decide equality. Defined.
Definition ea_fol_predicate_dec (x y : bool) : Dec.dec (x = y).
Proof. unfold Dec.dec. decide equality. Defined.

Definition ea_fol_symbol_enum n : option ea_fol_symbol :=
  match n with 0 => Some EAFZero | 1 => Some EAFSucc | 2 => Some EAFExp
  | 3 => Some EAFAdd | 4 => Some EAFMul | _ => None end.
Lemma ea_fol_symbol_enum_correct : forall f, exists n, ea_fol_symbol_enum n = Some f.
Proof. intros []; [exists 0|exists 1|exists 2|exists 3|exists 4]; reflexivity. Qed.

Theorem ea_fragment_semantic_completeness
    (classical : forall P : Prop, ~ ~ P -> P)
    (T : ea_fol_formula -> Prop) p :
  (forall q, T q -> Bounded.closed q /\ EATheory.Provable EATheory.TEA (ea_decode q)) ->
  Bounded.closed p -> FragmentCore.valid_theory T p ->
  EATheory.Provable EATheory.TEA (ea_decode p).
Proof.
  intros HT Hclosed Hvalid. apply ea_fragment_theory_compile with T; [exact HT|].
  eapply (@completeness_standard_stability ea_fol_functions ea_fol_predicates
    ea_fol_function_dec ea_fol_predicate_dec
    ea_fol_symbol_enum ea_fol_symbol_enum_correct
    EnumerabilityFacts.bool_enum EnumerabilityFacts.enumerator__T_bool T p).
  - intros q Hq. exact (proj1 (HT q Hq)).
  - exact Hclosed.
  - unfold stable. apply classical.
  - exact Hvalid.
Qed.

Print Assumptions ea_fragment_semantic_completeness.
