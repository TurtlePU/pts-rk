(** The small-domain branch of margin removal.
    If a fixed standard numeral is absent, the actual natural domain has a
    finite standard bound. Truth of the accepted Pi1 source sentence then
    transfers through the exact partial full-NAT arithmetic graphs. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List NArith.NArith Lia.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HSetSemantics HSetoidSemantics HSetoidFacts HSetoidScopedSemantics
  HStandardNumerals HStandardArithmetic HFullNatGraphs HFullNatGraphLaws
  ArithmeticSemantics EAInterpretation EAStandardModel HFiniteMarginSemantics
  HFiniteMarginConsequence HModelCompleteness.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Local Opaque h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template.
Local Opaque hfg_add hfg_mul hfg_exp.

Definition hsd_interpretation n := h_nat_interpretation n
  h_full_nat_exp_template h_full_nat_add_template h_full_nat_mul_template.

Theorem hsd_interpretation_scoped n : interpretation_scopedb (hsd_interpretation n) = true.
Proof.
  apply h_nat_interpretation_scoped; [apply h_full_nat_exp_template_scoped|
    apply h_full_nat_add_template_scoped|apply h_full_nat_mul_template_scoped].
Qed.
Theorem hsd_interpretation_language n : interpretation_languageb (hsd_interpretation n) = true.
Proof.
  apply h_nat_interpretation_language; [apply h_full_nat_exp_template_language|
    apply h_full_nat_add_template_language|apply h_full_nat_mul_template_language].
Qed.

Lemma hsd_instantiate2_denote M rho p a b : scoped 2 p = true ->
  (hs_formula_denote M rho (instantiate2 p a b) <->
   hs_template_denote M [hs_term_denote M rho a; hs_term_denote M rho b] p).
Proof.
  intro Hp. unfold instantiate2. rewrite hs_formula_denote_subst.
  apply (hs_formula_denote_ext_scoped M 2); [exact Hp|].
  intros [|[|i]] Hi; [reflexivity|reflexivity|lia].
Qed.
Lemma hsd_instantiate3_denote M rho p a b c : scoped 3 p = true ->
  (hs_formula_denote M rho (instantiate3 p a b c) <->
   hs_template_denote M [hs_term_denote M rho a; hs_term_denote M rho b;
     hs_term_denote M rho c] p).
Proof.
  intro Hp. unfold instantiate3. rewrite hs_formula_denote_subst.
  apply (hs_formula_denote_ext_scoped M 3); [exact Hp|].
  intros [|[|[|i]]] Hi; [reflexivity|reflexivity|reflexivity|lia].
Qed.

Theorem hsd_atomic_correspondence M (classic : h_classical) (HM : hs_model M)
    (addcert : hfg_add_laws) (mulcert : hfg_mul_laws)
    (expcert : hfg_exp_laws) p :
  (match p with Imp _ _ | Not _ | All _ => false | _ => true end) = true ->
  formula_wf TPred p = true -> forall rho sigma,
  (forall i, hsn_numeral M (N.to_nat (sigma i)) (rho i)) ->
  (hfm_denote M (hsd_interpretation 0) (hss_nat M) rho p <->
    predicate_arithmetic_denote sigma p).
Proof.
  destruct p as [t u|r t|r t u|r t u v|p q|p|p]; intros Hatom Hw rho sigma Hr; try discriminate.
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Ht Hu].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct (predicate_term_is_variable u Hu) as [j ->].
    change (hs_equality M (rho i) (rho j) <-> sigma i = sigma j).
    rewrite (hsn_numeral_equality_iff M classic HM _ _ _ _ (Hr i) (Hr j)).
    exact (N2Nat.inj_iff _ _).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [_ Ht].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    change (hs_formula_denote M rho (empty (Var i)) <-> sigma i = 0%N).
    rewrite hss_empty_denote, (hsn_numeral_empty_iff M classic HM _ _ (Hr i)).
    exact (N2Nat.inj_iff (sigma i) 0).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[_ Ht] Hu].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct (predicate_term_is_variable u Hu) as [j ->].
    destruct r as [|[|r]].
    + change (hs_formula_denote M rho (Or (mem (Var i) (Var j)) (Eq (Var i) (Var j))) <->
        (sigma i <= sigma j)%N).
      rewrite (hss_denote_or M classic).
      change ((hs_membership M (rho i) (rho j) \/ hs_equality M (rho i) (rho j)) <->
        (sigma i <= sigma j)%N).
      rewrite (hsn_numeral_order_iff M classic HM _ _ _ _ (Hr i) (Hr j)). lia.
    + change (hs_formula_denote M rho (successor (Var i) (Var j)) <-> N.succ (sigma i) = sigma j).
      rewrite (hss_successor_denote M classic),
        (hsn_numeral_successor_iff M classic HM _ _ _ (Hr i)).
      split.
      * intro Hs. apply N2Nat.inj. rewrite N2Nat.inj_succ.
        exact (hsn_numeral_index_unique M classic HM _ _ _ Hs (Hr j)).
      * intro E. rewrite <- N2Nat.inj_succ, E. apply Hr.
    + change (hs_formula_denote M rho (instantiate2 h_full_nat_exp_template (Var i) (Var j)) <->
        (2 ^ sigma i = sigma j)%N).
      rewrite (hsd_instantiate2_denote M rho _ _ _ h_full_nat_exp_template_scoped).
      change (hfg_exp M (rho i) (rho j) <-> (2 ^ sigma i = sigma j)%N).
      rewrite (hsa_exp_values M classic HM addcert expcert _ _ _ _ (Hr i) (Hr j)).
      change ((N.to_nat 2 ^ N.to_nat (sigma i) = N.to_nat (sigma j)) <->
        (2 ^ sigma i = sigma j)%N).
      rewrite <- N2Nat.inj_pow. apply N2Nat.inj_iff.
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[[_ Ht] Hu] Hv].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct (predicate_term_is_variable u Hu) as [j ->].
    destruct (predicate_term_is_variable v Hv) as [k ->].
    destruct r.
    + change (hs_formula_denote M rho (instantiate3 h_full_nat_add_template (Var i) (Var j) (Var k)) <->
        (sigma i + sigma j = sigma k)%N).
      rewrite (hsd_instantiate3_denote M rho _ _ _ _ h_full_nat_add_template_scoped).
      change (hfg_add M (rho i) (rho j) (rho k) <-> (sigma i + sigma j = sigma k)%N).
      rewrite (hsa_add_values M classic HM addcert _ _ _ _ _ _ (Hr i) (Hr j) (Hr k)).
      rewrite <- N2Nat.inj_add. apply N2Nat.inj_iff.
    + change (hs_formula_denote M rho (instantiate3 h_full_nat_mul_template (Var i) (Var j) (Var k)) <->
        (sigma i * sigma j = sigma k)%N).
      rewrite (hsd_instantiate3_denote M rho _ _ _ _ h_full_nat_mul_template_scoped).
      change (hfg_mul M (rho i) (rho j) (rho k) <-> (sigma i * sigma j = sigma k)%N).
      rewrite (hsa_mul_values M classic HM addcert mulcert _ _ _ _ _ _ (Hr i) (Hr j) (Hr k)).
      rewrite <- N2Nat.inj_mul. apply N2Nat.inj_iff.
Qed.

Theorem hsd_bounded_correspondence M (classic : h_classical) (HM : hs_model M)
    (addcert : hfg_add_laws) (mulcert : hfg_mul_laws)
    (expcert : hfg_exp_laws) p :
  bounded p -> formula_wf TPred p = true -> forall rho sigma,
  (forall i, hsn_numeral M (N.to_nat (sigma i)) (rho i)) ->
  (hfm_denote M (hsd_interpretation 0) (hss_nat M) rho p <->
    predicate_arithmetic_denote sigma p).
Proof.
  intro Hb. induction Hb; intros Hw rho sigma Hr.
  1-4: apply (hsd_atomic_correspondence M classic HM addcert mulcert expcert);
    [reflexivity|exact Hw|exact Hr].
  - cbn [formula_wf] in Hw. cbn [hfm_denote predicate_arithmetic_denote].
    now rewrite (IHHb Hw rho sigma Hr).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Hp Hq].
    cbn [hfm_denote predicate_arithmetic_denote].
    now rewrite (IHHb1 Hp rho sigma Hr), (IHHb2 Hq rho sigma Hr).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[[_ _] Ht] Hp].
    destruct (predicate_term_is_variable t Ht) as [j ->].
    destruct j as [|j]; [discriminate|].
    change ((forall x, hss_nat M x ->
      hfm_denote M (hsd_interpretation 0) (hss_nat M) (hs_extend M x rho)
        (Rel2 0 (Var 0) (Var (S j))) ->
      hfm_denote M (hsd_interpretation 0) (hss_nat M) (hs_extend M x rho) p) <->
      forall x : N, (x <= sigma j)%N -> predicate_arithmetic_denote (extend_valuation x sigma) p).
    split.
    + intros Hall x Hle.
      destruct (hsn_numeral_below_exists M classic HM (N.to_nat (sigma j)) (rho j)
        (Hr j) (N.to_nat x) ltac:(lia)) as [y [Hy Hbelow]].
      assert (Hr' : forall i, hsn_numeral M (N.to_nat (extend_valuation x sigma i))
        (hs_extend M y rho i)).
      { intros [|i]; cbn [extend_valuation hs_extend]; [exact Hy|apply Hr]. }
      apply (proj1 (IHHb Hp (hs_extend M y rho) (extend_valuation x sigma) Hr')).
      apply (Hall y (hsn_numeral_natural M classic HM _ _ Hy)).
      apply (proj2 (hfm_order_denote M classic h_full_nat_exp_template h_full_nat_add_template
        h_full_nat_mul_template (hss_nat M) (hs_extend M y rho) (Var 0) (Var (S j)))).
      exact Hbelow.
    + intros Hall x Hx Hle.
      apply (proj1 (hfm_order_denote M classic h_full_nat_exp_template h_full_nat_add_template
        h_full_nat_mul_template (hss_nat M) (hs_extend M x rho) (Var 0) (Var (S j)))) in Hle.
      destruct (hsn_numeral_below M classic HM (N.to_nat (sigma j)) (rho j) x (Hr j) Hle)
        as [n [Hn Hnum]].
      assert (Hr' : forall i, hsn_numeral M (N.to_nat (extend_valuation (N.of_nat n) sigma i))
        (hs_extend M x rho i)).
      { intros [|i]; cbn [extend_valuation hs_extend]; [now rewrite Nat2N.id|apply Hr]. }
      apply (proj2 (IHHb Hp (hs_extend M x rho) (extend_valuation (N.of_nat n) sigma) Hr')).
      apply Hall. lia.
Qed.

Theorem hsd_predicate_ext p rho tau :
  (forall i, rho i = tau i) ->
  (predicate_arithmetic_denote rho p <-> predicate_arithmetic_denote tau p).
Proof.
  revert rho tau. induction p as [t u|r t|r t u|r t u v|p IHp q IHq|p IHp|p IHp];
    intros rho tau H; cbn [predicate_arithmetic_denote].
  - now rewrite (@term_denote_ext rho tau t H), (@term_denote_ext rho tau u H).
  - now rewrite (@term_denote_ext rho tau t H).
  - destruct r as [|[|r]]; now rewrite (@term_denote_ext rho tau t H), (@term_denote_ext rho tau u H).
  - destruct r; now rewrite (@term_denote_ext rho tau t H), (@term_denote_ext rho tau u H),
      (@term_denote_ext rho tau v H).
  - now rewrite (IHp rho tau H), (IHq rho tau H).
  - now rewrite (IHp rho tau H).
  - assert (Hx : forall x i, extend_valuation x rho i = extend_valuation x tau i).
    { intros x [|i]; cbn [extend_valuation]; auto. }
    split; intros Hall x; apply (IHp _ _ (Hx x)), Hall.
Qed.

Theorem hsd_standard_prefix_matrix k p :
  (forall sigma, predicate_arithmetic_denote sigma (hfm_prefix k p)) ->
  forall sigma, predicate_arithmetic_denote sigma p.
Proof.
  induction k; intros H sigma; [exact (H sigma)|].
  apply IHk. intro tau.
  apply (proj1 (hsd_predicate_ext (hfm_prefix k p)
    (extend_valuation (tau 0) (fun i => tau (S i))) tau ltac:(intros [|i]; reflexivity))).
  exact (H (fun i => tau (S i)) (tau 0)).
Qed.

Theorem hsd_denote_domain M I D E p :
  (forall x, D x <-> E x) -> forall rho,
  (hfm_denote M I D rho p <-> hfm_denote M I E rho p).
Proof.
  intro Hdomain. induction p; intro rho; cbn [hfm_denote]; try reflexivity.
  - now rewrite IHp1, IHp2.
  - now rewrite IHp.
  - split; intros Hall x Hx; apply IHp, Hall; apply Hdomain; exact Hx.
Qed.

Theorem hsd_nat_translation_denote M (classic : h_classical) (HM : hs_model M) p rho :
  hs_formula_denote M rho (translate (hsd_interpretation 0) p) <->
  hfm_denote M (hsd_interpretation 0) (hss_nat M) rho p.
Proof.
  unfold hsd_interpretation. rewrite (hfm_translation_denote M classic).
  apply hsd_denote_domain. intro x. unfold hfm_margin. cbn [hss_rank_margin].
  split; [tauto|intro Hx; split; [exact Hx|apply hs_model_reflexive, HM]].
Qed.

Theorem hsd_finite_valuation M (classic : h_classical) (HM : hs_model M) bound :
  (~ exists a, hsn_numeral M bound a) -> forall n rho,
  (forall i, i < n -> hss_nat M (rho i)) ->
  exists sigma : valuation, forall i, i < n -> hsn_numeral M (N.to_nat (sigma i)) (rho i).
Proof.
  intros Hmissing n. induction n; intros rho Hr.
  - exists (fun _ => 0%N). intros i Hi. lia.
  - destruct (IHn rho ltac:(intros i Hi; apply Hr; lia)) as [sigma Hsigma].
    destruct (hsn_missing_numeral_bound M classic HM bound Hmissing (rho n) ltac:(apply Hr; lia))
      as [j [Hj Hnum]].
    exists (fun i => if Nat.eqb i n then N.of_nat j else sigma i).
    intros i Hi. destruct (Nat.eqb i n) eqn:E.
    + apply Nat.eqb_eq in E. subst i. now rewrite Nat2N.id.
    + apply Nat.eqb_neq in E. apply Hsigma. lia.
Qed.

Theorem hsd_small_domain_truth M (classic : h_classical) (HM : hs_model M)
    (addcert : hfg_add_laws) (mulcert : hfg_mul_laws)
    (expcert : hfg_exp_laws) bound phi :
  (~ exists a, hsn_numeral M bound a) -> pi1_pred_sentenceb phi = true ->
  (forall sigma, predicate_arithmetic_denote sigma phi) ->
  forall rho, hs_formula_denote M rho (translate (hsd_interpretation 0) phi).
Proof.
  intros Hmissing Hpi Htruth rho.
  destruct (hfm_accepted_decompose phi Hpi)
    as [arity [q [Harity [-> [Hb [Hq Hscope]]]]]].
  pose proof (hsd_standard_prefix_matrix arity q Htruth) as Hqtruth.
  apply (proj2 (hsd_nat_translation_denote M classic HM _ rho)).
  apply (proj2 (hfm_prefix_denote M (hsd_interpretation 0) (hss_nat M) arity q rho)).
  intros tau Htau Htail.
  destruct (hsd_finite_valuation M classic HM bound Hmissing arity tau Htau) as [sigma Hsigma].
  pose (gamma := hfm_anchor_valuation M arity tau).
  pose (sigma' := fun i => if i <? arity then sigma i else sigma 0).
  assert (Hgamma : forall i, hsn_numeral M (N.to_nat (sigma' i)) (gamma i)).
  { intro i. unfold gamma, hfm_anchor_valuation, sigma'.
    destruct (i <? arity) eqn:E; apply Hsigma; [now apply Nat.ltb_lt|exact Harity]. }
  apply (proj1 (hfm_denote_ext_scoped M (hsd_interpretation 0) (hss_nat M) q arity gamma tau
    (hsd_interpretation_scoped 0) Hscope (hfm_anchor_agrees M arity tau))).
  apply (proj2 (hsd_bounded_correspondence M classic HM addcert mulcert expcert q Hb Hq
    gamma sigma' Hgamma)). exact (Hqtruth sigma').
Qed.

Theorem hsd_ea_double_superexp_small (classic : h_classical)
    (addcert : hfg_add_laws) (mulcert : hfg_mul_laws)
    (expcert : hfg_exp_laws) bound phi :
  pi1_pred_sentenceb phi = true -> Provable TEA (ea_double_superexp_translation phi) ->
  forall M, hs_model M -> (~ exists a, hsn_numeral M bound a) ->
  forall rho, hs_formula_denote M rho (translate (hsd_interpretation 0) phi).
Proof.
  intros Hpi Hproof M HM Hmissing rho.
  apply (hsd_small_domain_truth M classic HM addcert mulcert expcert bound phi Hmissing Hpi).
  exact (ea_double_superexp_standard_sound classic phi Hproof).
Qed.

Definition hsd_missing_formula bound := Not (Ex (hsn_numeral_template bound)).

Theorem hsd_missing_formula_language bound : formula_wf TH (hsd_missing_formula bound) = true.
Proof. apply hsn_numeral_template_language. Qed.
Theorem hsd_missing_formula_closed bound : closed (hsd_missing_formula bound) = true.
Proof. apply hsn_numeral_template_scoped. Qed.
Theorem hsd_missing_formula_denote M (classic : h_classical) bound rho :
  hs_formula_denote M rho (hsd_missing_formula bound) <-> ~ exists a, hsn_numeral M bound a.
Proof.
  unfold hsd_missing_formula. rewrite hss_denote_not, (hss_denote_ex M classic).
  setoid_rewrite (hsn_numeral_template_denote M classic).
  cbn [hs_extend]. reflexivity.
Qed.

Theorem hsd_ea_double_superexp_small_proof (classic : h_classical)
    (addcert : hfg_add_laws) (mulcert : hfg_mul_laws)
    (expcert : hfg_exp_laws) bound phi :
  pi1_pred_sentenceb phi = true -> Provable TEA (ea_double_superexp_translation phi) ->
  Provable TH (Imp (hsd_missing_formula bound) (translate (hsd_interpretation 0) phi)).
Proof.
  intros Hpi Hproof.
  assert (Hsrc : formula_wf TPred phi = true /\ closed phi = true).
  { unfold pi1_pred_sentenceb in Hpi. repeat rewrite andb_true_iff in Hpi. tauto. }
  destruct Hsrc as [Hwf Hclosed].
  apply (@h_model_semantic_completeness classic).
  - cbn [formula_wf]. rewrite hsd_missing_formula_language.
    cbn [andb]. apply translate_language; [apply hsd_interpretation_language|exact Hwf].
  - change (closed (hsd_missing_formula bound) && closed (translate (hsd_interpretation 0) phi) = true).
    rewrite hsd_missing_formula_closed. cbn [andb].
    apply translate_closed; [apply hsd_interpretation_scoped|exact Hclosed].
  - intros M HM rho Hmissing.
    apply (hsd_ea_double_superexp_small classic addcert mulcert expcert bound phi Hpi Hproof M HM).
    exact (proj1 (hsd_missing_formula_denote M classic bound rho) Hmissing).
Qed.

Print Assumptions hsd_atomic_correspondence.
Print Assumptions hsd_bounded_correspondence.
Print Assumptions hsd_finite_valuation.
Print Assumptions hsd_small_domain_truth.
Print Assumptions hsd_ea_double_superexp_small.
Print Assumptions hsd_ea_double_superexp_small_proof.
