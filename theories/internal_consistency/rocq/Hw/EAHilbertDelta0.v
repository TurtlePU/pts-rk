(** Shallow bounded quantifiers are reduced to the original EA Delta0
    grammar by actual Hilbert equivalences.  In particular, the double
    negation introduced by [Ex (And ...)] is proved away, not ignored by
    the axiom recognizer. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From Hw Require Import Syntax Hilbert Theories EAHilbertSubstitution
  EAHilbertMM0Bridge EAMM0LogicalRules.
Set Implicit Arguments.

Definition eamm_equivalent (p q : formula) : Prop :=
  Provable TEA (Imp p q) /\ Provable TEA (Imp q p).

Lemma eamm_equivalent_language p q : eamm_equivalent p q ->
  formula_wf TEA p = true /\ formula_wf TEA q = true.
Proof.
  intros [H _]. apply provable_language in H. now apply andb_true_iff in H.
Qed.

Lemma eamm_equivalent_refl p : formula_wf TEA p = true -> eamm_equivalent p p.
Proof. intro H. split; now apply ea_logic_identity. Qed.

Lemma eamm_equivalent_sym p q : eamm_equivalent p q -> eamm_equivalent q p.
Proof. intros [H1 H2]. now split. Qed.

Lemma eamm_equivalent_trans p q r :
  eamm_equivalent p q -> eamm_equivalent q r -> eamm_equivalent p r.
Proof.
  intros [Hpq Hqp] [Hqr Hrq]. split; eapply ea_logic_compose; eassumption.
Qed.

Lemma eamm_equivalent_not p q :
  eamm_equivalent p q -> eamm_equivalent (Not p) (Not q).
Proof.
  intros [Hpq Hqp]. split; now apply ea_logic_contrapose.
Qed.

Lemma eamm_equivalent_imp p p' q q' :
  eamm_equivalent p p' -> eamm_equivalent q q' ->
  eamm_equivalent (Imp p q) (Imp p' q').
Proof.
  intros [Hpp' Hp'p] [Hqq' Hq'q]. split; apply ea_logic_imp_mono; assumption.
Qed.

Lemma eamm_equivalent_all p q :
  eamm_equivalent p q -> eamm_equivalent (All p) (All q).
Proof. intros [Hpq Hqp]. split; now apply ea_logic_all_mono. Qed.

Lemma eamm_equivalent_and p p' q q' :
  eamm_equivalent p p' -> eamm_equivalent q q' ->
  eamm_equivalent (And p q) (And p' q').
Proof.
  intros Hp Hq. unfold And. apply eamm_equivalent_not, eamm_equivalent_imp;
    [exact Hp|now apply eamm_equivalent_not].
Qed.

Lemma eamm_equivalent_subst sigma p q :
  (forall n, term_wf TEA (sigma n) = true) -> eamm_equivalent p q ->
  eamm_equivalent (subst sigma p) (subst sigma q).
Proof.
  intros Hsigma [Hpq Hqp]. split.
  - exact (ea_provable_substitution Hpq sigma Hsigma).
  - exact (ea_provable_substitution Hqp sigma Hsigma).
Qed.

Lemma eamm_equivalent_double_negation p :
  formula_wf TEA p = true -> eamm_equivalent (Not (Not p)) p.
Proof.
  intro Hp. split; [now apply ea_logic_double_negation_elim|
    now apply ea_logic_double_negation].
Qed.

Theorem eamm_d0_normalization p : ea_mm0_delta0 p ->
  exists q, Delta0 TEA q /\ eamm_equivalent p q.
Proof.
  intro H. induction H as
    [a b Ha Hb|a b Ha Hb|p Hp [q [[Hqw Hqb] Hpq]]|
     p r Hp [q [[Hqw Hqb] Hpq]] Hr [s [[Hsw Hsb] Hrs]]|
     t p Ht Hfresh Hp [q [[Hqw Hqb] Hpq]]|
     t p Ht Hfresh Hp [q [[Hqw Hqb] Hpq]]].
  - exists (Eq a b). split.
    + split; [cbn; now rewrite Ha, Hb|constructor].
    + apply eamm_equivalent_refl. cbn. now rewrite Ha, Hb.
  - exists (le a b). split.
    + split; [cbn [le formula_wf rel2_ok]; now rewrite Ha, Hb|constructor].
    + apply eamm_equivalent_refl. cbn [le formula_wf rel2_ok]. now rewrite Ha, Hb.
  - exists (Not q). split.
    + split; [exact Hqw|now constructor].
    + now apply eamm_equivalent_not.
  - exists (Imp q s). split.
    + split; [cbn; now rewrite Hqw, Hsw|now constructor].
    + now apply eamm_equivalent_imp.
  - exists (All (Imp (le (Var 0) t) q)). split.
    + split.
      * cbn [formula_wf le rel2_ok term_wf]. now rewrite Ht, Hqw.
      * now apply B_All.
    + apply eamm_equivalent_all, eamm_equivalent_imp; [|exact Hpq].
      apply eamm_equivalent_refl. cbn [formula_wf le rel2_ok term_wf]. exact Ht.
  - exists (Not (All (Imp (le (Var 0) t) (Not q)))). split.
    + split.
      * cbn [formula_wf le rel2_ok term_wf]. now rewrite Ht, Hqw.
      * apply B_Not, B_All; [exact Hfresh|now apply B_Not].
    + unfold Ex, And. apply eamm_equivalent_not, eamm_equivalent_all.
      eapply eamm_equivalent_trans.
      * apply eamm_equivalent_double_negation.
        cbn [formula_wf le rel2_ok term_wf].
        rewrite Ht, (eamm_d0_language Hp). reflexivity.
      * apply eamm_equivalent_imp.
        -- apply eamm_equivalent_refl. cbn [formula_wf le rel2_ok term_wf]. exact Ht.
        -- now apply eamm_equivalent_not.
Qed.

Corollary eamm_d0_canonical_equivalent p : ea_mm0_delta0 p ->
  exists q, delta0b TEA q = true /\ eamm_equivalent p q.
Proof.
  intro H. destruct (eamm_d0_normalization H) as [q [Hq Heq]].
  exists q. split; [now apply delta0b_correct|exact Heq].
Qed.

Theorem eamm_induction_equivalent p q : eamm_equivalent p q ->
  eamm_equivalent (induction_formula p) (induction_formula q).
Proof.
  intro H. unfold induction_formula. apply eamm_equivalent_imp.
  - apply eamm_equivalent_and.
    + unfold subst0. apply eamm_equivalent_subst; [intros [|n]; reflexivity|exact H].
    + apply eamm_equivalent_all, eamm_equivalent_imp; [exact H|].
      apply eamm_equivalent_subst; [intros [|n]; reflexivity|exact H].
  - now apply eamm_equivalent_all.
Qed.

Theorem eamm_mm0_induction p :
  ea_mm0_delta0 p -> Provable TEA (induction_formula p).
Proof.
  intro H. destruct (eamm_d0_canonical_equivalent H) as [q [Hq Heq]].
  destruct (eamm_induction_equivalent Heq) as [_ Hqp].
  exact (D_MP Hqp (eamm_induction q Hq)).
Qed.

Print Assumptions eamm_d0_normalization.
Print Assumptions eamm_d0_canonical_equivalent.
Print Assumptions eamm_induction_equivalent.
Print Assumptions eamm_mm0_induction.
