(** Reduce the literal equality observation to its sixth data index. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction DefEq AbstractRewriting Preservation.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFiniteSpecialization
 DirectRFiniteData DirectRFiniteDomainPrefix DirectRFunctionalEvaluation DirectRProofs.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRTelescopeArguments
 DirectRBinaryTables DirectRFiniteTables DirectRRelationTables.
Import Codes Core Structural Foundations NegativeLogic FiniteSpecialization.
Unset Implicit Arguments.
Definition eq_suffix (d e:closed_term):Term nat 8 := Neg(app(app (shift V0)(data_fold d))(data_fold e)).
Definition eq_body : Term nat 2.
Proof.
  let t := eval cbv in Equality in
  lazymatch t with lam _ (lam _ ?b) => exact b end.
Defined.
Definition eq_instance (d e : closed_term) : closed_term :=
  subst (replace (transpose (fin_match d (@var nat 0))) eq_body) e.
Lemma eq_reduction d e : EqAt d e ↠ᵝ eq_instance d e.
Proof.
  unfold EqAt. rewrite lift_closed_zero.
  change (app (app (lam Domain (lam (lift_closed Domain) eq_body)) d) e
    ↠ᵝ eq_instance d e).
  eapply rtc_step; [apply step_app_left, step_beta |].
  eapply rtc_step; [apply step_beta |]. reflexivity.
Qed.
Lemma eq_instance_observation d e :
  eq_instance d e = data_observation_type (eq_suffix d e).
Proof.
  unfold eq_instance, subst. rewrite replace_replace.
  cbn [eq_body replace transpose fin_match eq_rect].
  unfold data_observation_type, observation_type, eq_suffix, data_fold,
    FunctionalEvaluation.evaluate, Neg, Arrow.
  cbn [telescope_product FiniteData.data_telescope FiniteDomainPrefix.law_telescope
    TelescopeArguments.telescope_inclusion rename weak].
  do 31 apply f_equal.
  f_equal. repeat f_equal.
  all: unfold lift_closed, shift; rewrite !rename_comp;
    rewrite ?replace_rename; cbn [fin_match]; rewrite ?replace_var; apply rename_ext;
    intro i; exact (match i with end).
Qed.
Lemma eq_observation_beta d e :
  EqAt d e =ᵝ data_observation_type (eq_suffix d e).
Proof.
  rewrite <- eq_instance_observation. apply def_equiv_prop.
  exists (eq_instance d e). split; [apply eq_reduction |reflexivity].
Qed.
Lemma eq_at_formation d e : Typed ε d Domain -> Typed ε e Domain ->
  Typed ε (EqAt d e) (𝓤 6).
Proof.
  intros Hd He. unfold EqAt. rewrite lift_closed_zero.
  eapply arrow_application; [|exact He].
  eapply arrow_application; [exact equality_formation |exact Hd].
Qed.
Lemma eq_observation_formation d e : Typed ε d Domain -> Typed ε e Domain ->
  Typed ε (data_observation_type (eq_suffix d e)) (𝓤 6).
Proof.
  intros Hd He. rewrite <- eq_instance_observation.
  eapply subject_reduction'.
  - exact (eq_at_formation d e Hd He).
  - constructor.
  - apply eq_reduction.
Qed.

Lemma different m n : m<>n -> let c:=S(Nat.min m n) in
 replace(FiniteData.data_substitution(S c))(eq_suffix(numeral m)(numeral n))=ᵝ Neg Top.
Proof.
 intros neq c;unfold eq_suffix,Neg;rewrite replace_arrow,!replace_application,replace_lift_closed,
 !data_fold_specialized,lift_closed_zero. apply arrow_beta;[|reflexivity].
 eapply beta_trans;[eapply beta_app;[eapply beta_app;[reflexivity|apply FunctionalEvaluation.finite_numeral_evaluation]|apply FunctionalEvaluation.finite_numeral_evaluation]|].
 eapply beta_trans;[apply (RelationTables.relation_table_action _ Nat.eqb);lia|].
 assert((Nat.min m c=?Nat.min n c)=false) by (apply Nat.eqb_neq;unfold c;lia).
 rewrite H;unfold RelationTables.entry;rewrite lift_closed_zero;reflexivity.
Qed.
Print Assumptions different.
