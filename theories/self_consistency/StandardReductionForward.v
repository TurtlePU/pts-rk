(** Forward preservation of an explicit normal-order fuel budget.
    The input is finite standard/readback evidence, never original typing. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  StandardReduction StandardReductionSteps StandardReductionNormal StandardReductionPullback.

Module StandardReductionForward.
Import NativeProofCodes.NativeProofCodes StandardReduction.StandardReduction
  StandardReductionSteps.StandardReductionSteps StandardReductionNormal.StandardReductionNormal
  StandardReductionPullback.StandardReductionPullback.

Lemma normal_targets_unique n t u v (p : @Std n t u) (q : Std t v) :
  normalb u=true -> normalb v=true -> u=v.
Proof.
  intros HU HV.
  pose proof (normal_target_exec (count p+count q) _ _ _ p HU ltac:(lia)) as EU.
  pose proof (normal_target_exec (count p+count q) _ _ _ q HV ltac:(lia)) as EV.
  congruence.
Qed.

Theorem forward_fuel fuel : forall n t normal (p : @Std n t normal),
  normalb normal=true -> count p<=fuel ->
  forall u (q : Std t u), RkEval.normalize fuel u=RkEval.Finished normal.
Proof.
  induction fuel as [|fuel IH]; intros n t normal p HN HP u q;
    destruct (RkEval.normal_step u) as [v|] eqn:ES.
  - destruct (pullback _ _ _ ES _ q) as [s [r [ET HR]]].
    destruct (progress _ _ _ p HN) as [[NT [Et EC]]|[s' [p' [ET' EC]]]].
    + rewrite (normal_none _ _ NT) in ET; discriminate.
    + lia.
  - assert (EU : normal=u) by (exact (normal_targets_unique _ _ _ _ p q HN (none_normal _ _ ES))).
    subst normal; cbn [RkEval.normalize RkEval.run_steps]; now rewrite ES.
  - destruct (pullback _ _ _ ES _ q) as [s [r [ET HR]]].
    destruct (progress _ _ _ p HN) as [[NT [Et EC]]|[s' [p' [ET' EC]]]].
    + rewrite (normal_none _ _ NT) in ET; discriminate.
    + assert (s=s') by congruence; subst s'.
      cbn [RkEval.normalize RkEval.run_steps]; rewrite ES; apply (IH _ _ _ p' HN ltac:(lia) _ r).
  - assert (EU : normal=u) by (exact (normal_targets_unique _ _ _ _ p q HN (none_normal _ _ ES))).
    subst normal; cbn [RkEval.normalize RkEval.run_steps]; now rewrite ES.
Qed.

Lemma after_original n (u v : Term nat n) : step nat n u v ->
  forall t (p : Std t u), exists q : Std t v, count q<=1+nodes u*count p.
Proof.
  intros E t p; destruct (step_code_complete _ _ E) as [s [ES ET]].
  subst u v; destruct (after_step _ s t p) as [q HQ]; exists q; exact HQ.
Qed.

Theorem original_steps_standard n (t u : Term nat n) : reduces_to nat n t u ->
  forall s, Std s t -> inhabited (Std s u).
Proof.
  intro H; induction H; intros s p; [constructor; exact p |].
  destruct (after_original _ _ _ H _ p) as [q HQ]; apply IHRTC,q.
Qed.

Corollary reduction_preserves_fuel n t normal (p : @Std n t normal) u fuel :
  normalb normal=true -> count p<=fuel -> reduces_to nat n t u ->
  RkEval.normalize fuel u=RkEval.Finished normal.
Proof.
  intros HN HP HR; destruct (original_steps_standard _ _ _ HR _ (identity t)) as [q].
  exact (forward_fuel fuel _ _ _ p HN HP _ q).
Qed.

End StandardReductionForward.
Print Assumptions StandardReductionForward.forward_fuel.
Print Assumptions StandardReductionForward.reduction_preserves_fuel.
