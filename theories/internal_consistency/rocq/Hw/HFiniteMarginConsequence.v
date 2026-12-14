(** From validity on the actual intersection cut to an H proof at a finite
    margin. Compactness keeps all counterexample parameters in one valuation.

    The remaining arithmetic premise is [hfm_cut_valid]: ordinary validity
    of the source predicate sentence on the subtype of natural ordinals in
    every finite margin, with the same chosen H arithmetic graph formulas.
    Neither compactness nor conservation is assumed. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HFiniteMarginSemantics HModelCompleteness HModelCompactness
  CertifiedProofSearch EAInterpretation.
Unset Implicit Arguments.

Fixpoint hfm_witnesses (k n : nat) : formula :=
  match k with
  | 0 => All (Eq (Var 0) (Var 0))
  | S j => And (hfm_witnesses j n)
      (instantiate1 (h_nat_minus_template n) (Var j))
  end.

Theorem hfm_witnesses_language k n : formula_wf TH (hfm_witnesses k n) = true.
Proof.
  induction k; [reflexivity|].
  cbn [hfm_witnesses And formula_wf]. rewrite IHk.
  apply language_instantiate1; [apply h_nat_minus_template_language|reflexivity].
Qed.

Theorem hfm_witnesses_denote M (classic : h_classical) :
  hs_model M -> forall k n rho,
  hs_formula_denote M rho (hfm_witnesses k n) <->
  forall i, i < k -> hfm_margin M n (rho i).
Proof.
  intros HM k. induction k; intros n rho; cbn [hfm_witnesses].
  - split.
    + intros _ i Hi. lia.
    + intros _ x. apply hs_model_reflexive, HM.
  - rewrite (hss_denote_and M classic), (IHk n rho),
      hss_instantiate1_denote, (hss_nat_minus_template_denote M classic).
    change (((forall i, i < k -> hfm_margin M n (rho i)) /\
      hfm_margin M n (rho k)) <-> forall i, i < S k -> hfm_margin M n (rho i)).
    split.
    + intros [H Hk] i Hi. destruct (Nat.lt_ge_cases i k); [now apply H|].
      assert (i = k) by lia. now subst.
    + intro H. split; [intros i Hi; apply H; lia|apply H; lia].
Qed.

Definition hfm_anchor_valuation M k (rho : hs_valuation M) : hs_valuation M :=
  fun i => if i <? k then rho i else rho 0.

Theorem hfm_anchor_agrees M k rho :
  forall i, i < k -> hfm_anchor_valuation M k rho i = rho i.
Proof.
  intros i Hi. unfold hfm_anchor_valuation. now rewrite (proj2 (Nat.ltb_lt _ _) Hi).
Qed.

Theorem hfm_anchor_domain M k rho (D : hs_carrier M -> Prop) :
  0 < k -> (forall i, i < k -> D (rho i)) ->
  forall i, D (hfm_anchor_valuation M k rho i).
Proof.
  intros Hk H i. unfold hfm_anchor_valuation.
  destruct (i <? k) eqn:Hi; apply H; [now apply Nat.ltb_lt|exact Hk].
Qed.

Theorem h_finite_margin_consequence
    (classic : h_classical) (e a m phi : formula) :
  scoped 2 e = true -> scoped 3 a = true -> scoped 3 m = true ->
  formula_wf TH e = true -> formula_wf TH a = true -> formula_wf TH m = true ->
  pi1_pred_sentenceb phi = true ->
  hfm_cut_valid (h_nat_interpretation 0 e a m) phi ->
  exists n, Provable TH (translate (h_nat_interpretation n e a m) phi).
Proof.
  intros Hse Hsa Hsm Hwe Hwa Hwm Hpi Hcut.
  assert (Hsrc : formula_wf TPred phi = true /\ closed phi = true).
  { unfold pi1_pred_sentenceb in Hpi. repeat rewrite andb_true_iff in Hpi. tauto. }
  destruct Hsrc as [Hsrc Hclosed].
  destruct (hfm_accepted_decompose phi Hpi) as [k [q [Hk [Ephi [Hbounded [Hqw Hqs]]]]]].
  subst phi.
  pose (I0 := h_nat_interpretation 0 e a m).
  assert (HI0s : interpretation_scopedb I0 = true).
  { apply h_nat_interpretation_scoped; assumption. }
  assert (HI0w : interpretation_languageb I0 = true).
  { apply h_nat_interpretation_language; assumption. }
  assert (Htarget : forall n,
      formula_wf TH (translate (h_nat_interpretation n e a m) (hfm_prefix k q)) = true /\
      closed (translate (h_nat_interpretation n e a m) (hfm_prefix k q)) = true).
  { intro n. split.
    - apply translate_language; [apply h_nat_interpretation_language|]; assumption.
    - apply translate_closed; [apply h_nat_interpretation_scoped|]; assumption. }
  apply classic. intro Hnone.
  assert (Hfinite : forall N, exists M : h_setoid_structure, hs_model M /\
      exists rho : hs_valuation M,
        hs_formula_denote M rho (Not (hfm_matrix I0 q)) /\
        forall n, n <= N -> hs_formula_denote M rho (hfm_witnesses k n)).
  { intro N.
    destruct (@h_model_countermodel classic
      (translate (h_nat_interpretation N e a m) (hfm_prefix k q))
      (proj1 (Htarget N)) (proj2 (Htarget N))) as [M [HM [rho Hfalse]]].
    { intro Hp. apply Hnone. now exists N. }
    assert (Hfalse' : ~ hfm_denote M I0 (hfm_margin M N) rho (hfm_prefix k q)).
    { intro H. apply Hfalse.
      apply (proj2 (hfm_translation_denote M classic N e a m _ rho)). exact H. }
    destruct (hfm_prefix_counterexample M classic I0 (hfm_margin M N) k q rho Hfalse')
      as [tau [Htau Hmatrix]].
    pose (gamma := hfm_anchor_valuation M k tau).
    assert (Hgamma : forall i, hfm_margin M N (gamma i)).
    { apply hfm_anchor_domain; assumption. }
    assert (Hgammafalse : ~ hfm_denote M I0 (hfm_margin M N) gamma q).
    { intro H. apply Hmatrix.
      apply (proj1 (hfm_denote_ext_scoped M I0 (hfm_margin M N) q k gamma tau
        HI0s Hqs (hfm_anchor_agrees M k tau))). exact H. }
    exists M. split; [exact HM|]. exists gamma. split.
    - intro H. apply Hgammafalse.
      apply (proj2 (hfm_bounded_absolute M classic e a m (hfm_margin M N) q
        (hfm_margin_downward M classic HM N) Hbounded Hqw gamma Hgamma)).
      apply (proj1 (hfm_matrix_denote M I0 q gamma)), H.
    - intros n Hn. apply (proj2 (hfm_witnesses_denote M classic HM k n gamma)).
      intros i Hi. eapply (hfm_margin_mono M classic); [exact HM|exact Hn|apply Hgamma]. }
  destruct (@h_model_compactness_with_fixed_formula classic
    (Not (hfm_matrix I0 q)) (hfm_witnesses k)) as [M [HM [rho [Hfailure Hmargins]]]].
  - apply hfm_matrix_language; assumption.
  - intro n. apply hfm_witnesses_language.
  - exact Hfinite.
  - assert (Hrho : forall i, i < k -> hss_core_nat M (rho i)).
    { intros i Hi. split.
      - exact (proj1 ((proj1 (hfm_witnesses_denote M classic HM k 0 rho))
          (Hmargins 0) i Hi)).
      - intro n. exact (proj2 ((proj1 (hfm_witnesses_denote M classic HM k n rho))
          (Hmargins n) i Hi)). }
    pose (gamma := hfm_anchor_valuation M k rho).
    assert (Hgamma : forall i, hss_core_nat M (gamma i)).
    { apply hfm_anchor_domain; assumption. }
    pose proof (hfm_cut_valid_matrix I0 k q Hcut M HM gamma Hgamma) as Hmatrix.
    apply (proj1 (hfm_bounded_absolute M classic e a m (hss_core_nat M) q
      (hfm_core_downward M classic HM) Hbounded Hqw gamma Hgamma)) in Hmatrix.
    apply (proj2 (hfm_matrix_denote M I0 q gamma)) in Hmatrix.
    apply Hfailure.
    apply (proj1 (hfm_h_ext_scoped M (hfm_matrix I0 q) k gamma rho
      (hfm_matrix_scoped I0 q k HI0s Hqs) (hfm_anchor_agrees M k rho))).
    exact Hmatrix.
Qed.

(** This is the exact arithmetic boundary for the remaining cardinal/S
    isomorphism argument. Its conclusion is semantic cut validity, not
    finite-margin conservation. *)
Definition h_ea_superexp_cut_sound (e a m : formula) : Prop :=
  forall phi, pi1_pred_sentenceb phi = true ->
    Provable TEA (ea_superexp_translation phi) ->
    hfm_cut_valid (h_nat_interpretation 0 e a m) phi.

Theorem h_ea_to_h_finite_margin
    (classic : h_classical) (e a m phi : formula) :
  scoped 2 e = true -> scoped 3 a = true -> scoped 3 m = true ->
  formula_wf TH e = true -> formula_wf TH a = true -> formula_wf TH m = true ->
  h_ea_superexp_cut_sound e a m ->
  pi1_pred_sentenceb phi = true -> Provable TEA (ea_superexp_translation phi) ->
  exists n, Provable TH (translate (h_nat_interpretation n e a m) phi).
Proof.
  intros Hse Hsa Hsm Hwe Hwa Hwm Hsound Hpi Hp.
  apply (h_finite_margin_consequence classic e a m phi); try assumption.
  now apply Hsound.
Qed.

Definition h_finite_margin_checked
    (classic : h_classical) (e a m phi : formula)
    (Hse : scoped 2 e = true) (Hsa : scoped 3 a = true) (Hsm : scoped 3 m = true)
    (Hwe : formula_wf TH e = true) (Hwa : formula_wf TH a = true)
    (Hwm : formula_wf TH m = true) (Hpi : pi1_pred_sentenceb phi = true)
    (Hcut : hfm_cut_valid (h_nat_interpretation 0 e a m) phi) :
    CheckedFamily TH (fun n => translate (h_nat_interpretation n e a m) phi) :=
  @h_margin_proof_search (fun n => translate (h_nat_interpretation n e a m) phi)
    (h_finite_margin_consequence classic e a m phi Hse Hsa Hsm Hwe Hwa Hwm Hpi Hcut).

Definition h_ea_to_h_finite_margin_checked
    (classic : h_classical) (e a m phi : formula)
    (Hse : scoped 2 e = true) (Hsa : scoped 3 a = true) (Hsm : scoped 3 m = true)
    (Hwe : formula_wf TH e = true) (Hwa : formula_wf TH a = true)
    (Hwm : formula_wf TH m = true) (Hsound : h_ea_superexp_cut_sound e a m)
    (Hpi : pi1_pred_sentenceb phi = true)
    (Hp : Provable TEA (ea_superexp_translation phi)) :
    CheckedFamily TH (fun n => translate (h_nat_interpretation n e a m) phi) :=
  @h_margin_proof_search (fun n => translate (h_nat_interpretation n e a m) phi)
    (h_ea_to_h_finite_margin classic e a m phi Hse Hsa Hsm Hwe Hwa Hwm Hsound Hpi Hp).

Print Assumptions h_finite_margin_consequence.
Print Assumptions h_ea_to_h_finite_margin.
Print Assumptions h_finite_margin_checked.
Print Assumptions h_ea_to_h_finite_margin_checked.
