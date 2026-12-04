(** Compare the two spellings by derivations in the native Hilbert calculus.
    Each relativized binder consumes the same unary domain equivalence.
    The domain comparison itself is a separate arithmetic obligation. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories LogicalCertificates TheoryHilbertContext
  TheoryPropositionalSeeds EAHilbertMM0Bridge EAHilbertDelta0 ArithmeticGraphs
  TraceFormulas RelationalInterpretation EAInterpretation.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticScopedRenaming ArithmeticDoubleTowerDomain
  ArithmeticCutCheckerTrace.
From PTSHw Require HWArithmetic HWFormulaCodec HWFormulaC.

Module DS := ArithmeticDomainSyntax.ArithmeticDomainSyntax.
Module EA := HWFormulaCodec.EA.
Local Abbreviation encode := HWArithmetic.encode.
Local Abbreviation wf p := (formula_wf TEA p = true).
Local Abbreviation equiv := eamm_equivalent.

Lemma proved_equivalent p q : Provable TEA p -> Provable TEA q -> equiv p q.
Proof.
  intros Hp Hq. split; apply theory_context_empty_provable, theory_context_weaken;
    auto using provable_language, TC_theorem.
Qed.

Lemma reflexive_term t : term_wf TEA t = true -> Provable TEA (Eq t t).
Proof. intro H; eapply object_checker_sound, check_logical_refl; exact H. Qed.

Lemma false_at i : equiv HWArithmetic.falsum (Not (Eq (Var i) (Var i))).
Proof.
  apply eamm_equivalent_not, proved_equivalent; apply reflexive_term; reflexivity.
Qed.

Lemma negation_spelling p : wf p -> equiv (Imp p HWArithmetic.falsum) (Not p).
Proof.
  intro Hp. eapply eamm_equivalent_trans with (q := Imp p theory_false).
  - apply eamm_equivalent_imp; [now apply eamm_equivalent_refl|].
    apply eamm_equivalent_not, proved_equivalent.
    + apply reflexive_term; reflexivity.
    + apply D_Gen, reflexive_term; reflexivity.
  - split; [apply theory_provable_imfalse_not | apply theory_provable_not_imfalse]; exact Hp.
Qed.

Lemma negated_conjunction p q : wf p -> wf q -> equiv (Not (And p q)) (Imp p (Not q)).
Proof.
  intros Hp Hq. apply eamm_equivalent_double_negation.
  cbn [formula_wf]; now rewrite Hp, Hq.
Qed.

Lemma existential_spelling d e guard p q :
  equiv d e -> wf guard -> equiv p q ->
  equiv (Ex (And d (And guard p))) (Not (All (Imp e (Imp guard (Not q))))).
Proof.
  intros Hd Hg Hpq. destruct (eamm_equivalent_language Hd) as [Wd _].
  destruct (eamm_equivalent_language Hpq) as [Wp _].
  apply eamm_equivalent_not, eamm_equivalent_all.
  eapply eamm_equivalent_trans; [apply negated_conjunction; [exact Wd|cbn; now rewrite Hg, Wp]|].
  apply eamm_equivalent_imp; [exact Hd|].
  eapply eamm_equivalent_trans; [apply negated_conjunction; assumption|].
  apply eamm_equivalent_imp; [now apply eamm_equivalent_refl | now apply eamm_equivalent_not].
Qed.

Section Domain.
Variable D : EA.formula.
Variable domain : Syntax.formula.
Hypothesis domain_equiv : equiv (encode (DS.domain_at D 0)) domain.
Local Abbreviation interp := (ea_arithmetic_interpretation domain).

Lemma atom_alignment a slot : (forall i, slot i = i) ->
  encode (DS.relativize D (EA.embed_atom a)) =
  translate interp (HWFormulaCodec.atom a slot).
Proof. intro H; destruct a; cbn; now rewrite !H. Qed.

Theorem matrix_alignment p : forall slot anchor, (forall i, slot i = i) ->
  equiv (encode (DS.relativize D (EA.embed p)))
    (translate interp (HWFormulaCodec.matrix p slot anchor)).
Proof.
  induction p as [a| |p IHp q IHq|p IHp q IHq|p IHp q IHq|b p IH|b p IH];
    intros slot anchor Hslot; cbn [EA.embed HWFormulaCodec.matrix].
  - rewrite <- (atom_alignment a slot Hslot); apply eamm_equivalent_refl, HWArithmetic.language.
  - apply false_at.
  - apply eamm_equivalent_imp; [apply IHp|apply IHq]; exact Hslot.
  - apply eamm_equivalent_and; [apply IHp|apply IHq]; exact Hslot.
  - apply eamm_equivalent_imp; [apply eamm_equivalent_not, IHp|apply IHq]; exact Hslot.
  - apply eamm_equivalent_all, eamm_equivalent_imp; [exact domain_equiv|].
    apply eamm_equivalent_imp.
    + cbn; rewrite Hslot; apply eamm_equivalent_refl; reflexivity.
    + apply IH; intros [|i]; cbn [up_ren]; congruence.
  - cbn [EA.BEx DS.relativize HWArithmetic.encode bounded_exists translate
        ea_arithmetic_interpretation interp_domain].
    rewrite (Hslot b). apply existential_spelling; [exact domain_equiv|reflexivity|].
    apply IH; intros [|i]; cbn [up_ren]; congruence.
Qed.

Lemma sentence_alignment p :
  equiv (encode (DS.relativize D (EA.All (EA.All (EA.Not (EA.embed p))))))
    (translate interp (All (All (Not (HWFormulaCodec.matrix p (fun i => i) 0))))).
Proof.
  do 2 (apply eamm_equivalent_all, eamm_equivalent_imp; [exact domain_equiv|]).
  eapply eamm_equivalent_trans; [apply negation_spelling, HWArithmetic.language|].
  apply eamm_equivalent_not, matrix_alignment; reflexivity.
Qed.
End Domain.

(** After subcut transport, D can be the local spelling of the native cut. *)
Theorem source_2S_alignment D : HWFormulaCodec.Scope.formula_scope 1 D ->
  equiv (encode D) double_superexp_cut_template ->
  equiv (encode (DS.relativize D HWFormulaC.CheckArith.C)) HWFormulaC.source_2S.
Proof.
  intros HS HD. apply (sentence_alignment D double_superexp_cut_template).
  now rewrite (ArithmeticScopedRenaming.unary_zero D HS).
Qed.

Theorem consistency_alignment :
  equiv (encode (DS.domain_at ArithmeticDoubleTowerDomain.domain 0))
    double_superexp_cut_template ->
  equiv (encode ArithmeticCutCheckerTrace.consistency) HWFormulaC.source_2S.
Proof.
  intro H. exact (sentence_alignment ArithmeticDoubleTowerDomain.domain
    double_superexp_cut_template H HWFormulaC.CheckArith.A).
Qed.

Print Assumptions matrix_alignment.
Print Assumptions sentence_alignment.
Print Assumptions source_2S_alignment.
Print Assumptions consistency_alignment.
