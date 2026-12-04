(** Kernel-checked interfaces for the untrusted EA MMU proof producer.
    The broad MM0 bounded grammar is a syntactic certificate only: its
    reduction to the original EA induction scheme is proved downstream. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From Hw Require Import Syntax Hilbert Theories ArithmeticGraphs TraceFormulas EAHilbertSubstitution.
Set Implicit Arguments.

Lemma eamm_convert p q : p = q -> Provable TEA p -> Provable TEA q.
Proof. intros -> H. exact H. Qed.

Lemma eamm_axiom tag p :
  raw_axiom TEA tag = Some p -> formula_wf TEA p = true -> Provable TEA p.
Proof.
  intros H Hwf. apply (D_Ax tag). unfold axiom_formula.
  rewrite H. unfold guard. now rewrite Hwf.
Qed.

Theorem eamm_induction p :
  delta0b TEA p = true -> Provable TEA (induction_formula p).
Proof. intro H. exact (D_Ax (EAInd p) (delta0_induction_recognized p H)). Qed.

(** [t] is expressed under the binder; freshness is explicit.  In particular,
    [Ex (And ... p)] is retained literally.  It is not silently identified
    with the canonical bounded existential accepted by [boundedb]. *)
Inductive ea_mm0_delta0 : formula -> Prop :=
| EAMD_eq a b : term_wf TEA a = true -> term_wf TEA b = true ->
    ea_mm0_delta0 (Eq a b)
| EAMD_le a b : term_wf TEA a = true -> term_wf TEA b = true ->
    ea_mm0_delta0 (le a b)
| EAMD_not p : ea_mm0_delta0 p -> ea_mm0_delta0 (Not p)
| EAMD_im p q : ea_mm0_delta0 p -> ea_mm0_delta0 q ->
    ea_mm0_delta0 (Imp p q)
| EAMD_all t p : term_wf TEA t = true -> occurs_term 0 t = false ->
    ea_mm0_delta0 p -> ea_mm0_delta0 (All (Imp (le (Var 0) t) p))
| EAMD_ex t p : term_wf TEA t = true -> occurs_term 0 t = false ->
    ea_mm0_delta0 p -> ea_mm0_delta0 (Ex (And (le (Var 0) t) p)).

Lemma eamm_d0_eq a b :
  term_wf TEA a = true -> term_wf TEA b = true -> ea_mm0_delta0 (Eq a b).
Proof. apply EAMD_eq. Qed.
Lemma eamm_d0_le a b :
  term_wf TEA a = true -> term_wf TEA b = true -> ea_mm0_delta0 (le a b).
Proof. apply EAMD_le. Qed.
Lemma eamm_d0_not p : ea_mm0_delta0 p -> ea_mm0_delta0 (Not p).
Proof. apply EAMD_not. Qed.
Lemma eamm_d0_im p q :
  ea_mm0_delta0 p -> ea_mm0_delta0 q -> ea_mm0_delta0 (Imp p q).
Proof. apply EAMD_im. Qed.
Lemma eamm_d0_all t p :
  term_wf TEA t = true -> occurs_term 0 t = false -> ea_mm0_delta0 p ->
  ea_mm0_delta0 (All (Imp (le (Var 0) t) p)).
Proof. apply EAMD_all. Qed.
Lemma eamm_d0_ex t p :
  term_wf TEA t = true -> occurs_term 0 t = false -> ea_mm0_delta0 p ->
  ea_mm0_delta0 (Ex (And (le (Var 0) t) p)).
Proof. apply EAMD_ex. Qed.

Theorem eamm_d0_language p : ea_mm0_delta0 p -> formula_wf TEA p = true.
Proof.
  intro H. induction H; cbn [formula_wf le Ex And term_wf rel2_ok];
    now rewrite ?H, ?H0, ?IHea_mm0_delta0, ?IHea_mm0_delta0_1,
      ?IHea_mm0_delta0_2.
Qed.

Theorem eamm_d0_ren p rho : ea_mm0_delta0 p -> ea_mm0_delta0 (ren rho p).
Proof.
  intro H. revert rho. induction H; intro rho; cbn [ren le Ex And].
  - apply EAMD_eq; now rewrite term_wf_ren.
  - apply EAMD_le; now rewrite term_wf_ren.
  - apply EAMD_not. apply IHea_mm0_delta0.
  - apply EAMD_im; [apply IHea_mm0_delta0_1|apply IHea_mm0_delta0_2].
  - apply EAMD_all.
    + now rewrite term_wf_ren.
    + now rewrite occurs_zero_ren_up.
    + apply IHea_mm0_delta0.
  - apply EAMD_ex.
    + now rewrite term_wf_ren.
    + now rewrite occurs_zero_ren_up.
    + apply IHea_mm0_delta0.
Qed.

Theorem eamm_d0_subst p sigma :
  ea_mm0_delta0 p -> (forall n, term_wf TEA (sigma n) = true) ->
  ea_mm0_delta0 (subst sigma p).
Proof.
  intro H. revert sigma. induction H; intros sigma Hsigma;
    cbn [subst le Ex And].
  - apply EAMD_eq; now apply term_wf_subst.
  - apply EAMD_le; now apply term_wf_subst.
  - apply EAMD_not. now apply IHea_mm0_delta0.
  - apply EAMD_im; [now apply IHea_mm0_delta0_1|now apply IHea_mm0_delta0_2].
  - apply EAMD_all.
    + apply term_wf_subst; [now apply ea_substitution_language_up|exact H].
    + now rewrite occurs_zero_subst_up.
    + apply IHea_mm0_delta0. now apply ea_substitution_language_up.
  - apply EAMD_ex.
    + apply term_wf_subst; [now apply ea_substitution_language_up|exact H].
    + now rewrite occurs_zero_subst_up.
    + apply IHea_mm0_delta0. now apply ea_substitution_language_up.
Qed.

Lemma eamm_d0_convert p q : p = q -> ea_mm0_delta0 p -> ea_mm0_delta0 q.
Proof. intros -> H. exact H. Qed.

Lemma eamm_d0_all_shifted t p :
  term_wf TEA t = true -> ea_mm0_delta0 p ->
  ea_mm0_delta0 (All (Imp (le (Var 0) (ren_term S t)) p)).
Proof.
  intros Ht Hp. apply eamm_d0_all; [now rewrite term_wf_ren| |exact Hp].
  apply occurs_term_ren_S.
Qed.
Lemma eamm_d0_ex_shifted t p :
  term_wf TEA t = true -> ea_mm0_delta0 p ->
  ea_mm0_delta0 (Ex (And (le (Var 0) (ren_term S t)) p)).
Proof.
  intros Ht Hp. apply eamm_d0_ex; [now rewrite term_wf_ren| |exact Hp].
  apply occurs_term_ren_S.
Qed.

Ltac eamm_syntax :=
  repeat first
    [ progress cbv beta iota zeta delta [raw_axiom is_h is_ea is_hfinite guard
        ea_base_formula induction_formula succ_subst zero succ exp2 add mul le one
        Ex Iff And Or ren ren_term subst subst_term subst0 single up_ren up_subst]
    | rewrite <- ren_as_subst
    | rewrite <- ren_term_as_subst
    | rewrite ren_comp
    | rewrite ren_term_comp
    | rewrite subst_comp
    | rewrite subst_term_comp
    | rewrite subst_ren
    | rewrite subst_term_ren
    | rewrite ren_subst
    | rewrite ren_term_subst
    | rewrite ren_id
    | rewrite ren_term_id
    | rewrite subst_id
    | rewrite subst_term_id ];
  try reflexivity.

Print Assumptions eamm_convert.
Print Assumptions eamm_axiom.
Print Assumptions eamm_induction.
Print Assumptions eamm_d0_language.
Print Assumptions eamm_d0_ren.
Print Assumptions eamm_d0_subst.
Print Assumptions eamm_d0_convert.
