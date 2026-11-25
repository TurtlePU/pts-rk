(** Uniform operational beta agreement for the fused continuation loop.
    All intermediate generation and validity evidence is passed literally.
    The standard tower-count argument reuses the existing iterator theorem. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRStructural DirectREval.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import BranchingCarrier ResourceSourceLiftBinary
 NamedTemplates NamedBeta NamedOpenBeta PositiveNormalizationNativeTower
 PositiveNormalizationNativeTowerRealization PositiveNormalizationNativeTowerIteration
 PositiveNormalizationTowerIterationRealization PositiveNormalizationNativeContinuation.
Import ListNotations.
Module PositiveNormalizationContinuationRealization.
Import CommonCodes Core Structural
 PositiveNormalizationNativeTower.PositiveNormalizationNativeTower
 PositiveNormalizationNativeTowerRealization.PositiveNormalizationNativeTowerRealization
 PositiveNormalizationTowerIterationRealization.PositiveNormalizationTowerIterationRealization
 PositiveNormalizationNativeContinuation.PositiveNormalizationNativeContinuation
 NamedOpenBeta.NamedOpenBeta.
Definition use(f:closed_term)xs:=NamedBeta.NamedBeta.apply_spine f xs.
Definition Kont R P:=use continuation_family[R;P].
Definition Action R P d dg dp:=use transform[R;P;d;dg;dp].

Ltac input_spine:=
 cbn[parameters input_fields loop_args];
 repeat(eapply NamedBeta.NamedBeta.named_spine_cons;
  [cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
    NamedTemplates.NamedTemplates.names lookup napps fold_left K G
    ResourceSourceLiftBinary.ResourceSourceLiftBinary.C BranchingCarrier.BranchingCarrier.G];
   rewrite ?lift_closed_zero;reflexivity|
   rewrite ?lift_closed_zero;assumption|]);
 apply NamedBeta.NamedBeta.named_spine_nil.
Ltac result_evaluation:=
 cbn[NamedTemplates.NamedTemplates.evaluate NamedTemplates.NamedTemplates.update
  K napps fold_left];rewrite ?lift_closed_zero;reflexivity.
Theorem continuation_application R P:
 Typed ε R(𝓤 6) ->Typed ε P(close invariant eq_refl) ->Typed ε(Kont R P)(𝓤 7).
Proof.
 intros HR HP;unfold Kont,use;eapply NamedBeta.NamedBeta.named_spine_application with
 (F:=continuation_type)(fields:=[(900,NSort 6);(904,invariant)])
 (e:=NamedTemplates.NamedTemplates.names [])(body:=NSort 7);
 [input_spine|apply NamedTemplates.NamedTemplates.close_evaluate|result_evaluation|apply continuation_sorted].
Qed.
Theorem action_application R P d dg dp:
 Typed ε R(𝓤 6) ->Typed ε P(close invariant eq_refl) ->Typed ε d transition_type ->
 Typed ε dg(app generation_law d) ->Typed ε dp(use validity_law[P;d]) ->
 Typed ε(Action R P d dg dp)(Arrow(Kont R P)(Kont R P)).
Proof.
 intros HR HP Hd HG HV;unfold Action,use;eapply NamedBeta.NamedBeta.named_spine_application with
 (F:=transform_type)(fields:=parameters)(e:=NamedTemplates.NamedTemplates.names [])
 (body:=nArrow(K(NVar 900)(NVar 904))(K(NVar 900)(NVar 904)));
 [input_spine|apply NamedTemplates.NamedTemplates.close_evaluate|result_evaluation|apply transform_typed].
Qed.

Definition beta_names:=[0;1;2;3;4;5;6;7;8].
Definition beta_left:=napps(NClosed transform)(map NVar beta_names).
Definition beta_right:=napps(NVar 5)[napps(NVar 2)(map NVar[6;7]);
 napps(NVar 3)(map NVar[6;7]);napps(NVar 4)(map NVar[6;7;8])].
Theorem transform_schema:scoped beta_left beta_names eq_refl =ᵝ scoped beta_right beta_names eq_refl.
Proof. apply(RkEval.convert_equal_sound 8192);vm_compute;reflexivity. Qed.
Theorem transform_beta R P d dg dp k x gx px:
 use(app(Action R P d dg dp)k)[x;gx;px] =ᵝ
 use k[use d[x;gx];use dg[x;gx];use dp[x;gx;px]].
Proof.
 eapply(schema_beta beta_left beta_right beta_names eq_refl eq_refl
  (values[R;P;d;dg;dp;k;x;gx;px]));[exact transform_schema| |];
 cbn[beta_left beta_right beta_names NamedTemplates.NamedTemplates.evaluate
  valuation lookup values fin_match napps fold_left map];rewrite ?lift_closed_zero;reflexivity.
Qed.
Definition loop_names:=[0;1;2;3;4;5;6;7;8;9;10;11].
Definition loop_left:=napps(NClosed loop)(map NVar loop_names).
Definition loop_right:=napps(napps
 (NClosed(PositiveNormalizationNativeTowerIteration.PositiveNormalizationNativeTowerIteration.iteration tower))
 [K(NVar 0)(NVar 1);napps(NClosed transform)(map NVar[0;1;2;3;4]);
 NVar 5;NVar 6;NVar 7;NVar 8])(map NVar[9;10;11]).
Theorem loop_schema:scoped loop_left loop_names eq_refl =ᵝ scoped loop_right loop_names eq_refl.
Proof. apply(RkEval.convert_equal_sound 16384);vm_compute;reflexivity. Qed.
Theorem loop_beta R P d dg dp h b ht k x gx px:
 use loop[R;P;d;dg;dp;h;b;ht;k;x;gx;px] =ᵝ
 use(Iter tower(Kont R P)(Action R P d dg dp)h b ht k)[x;gx;px].
Proof.
 eapply(schema_beta loop_left loop_right loop_names eq_refl eq_refl
  (values[R;P;d;dg;dp;h;b;ht;k;x;gx;px]));[exact loop_schema| |];
 cbn[loop_left loop_right loop_names K NamedTemplates.NamedTemplates.evaluate
  valuation lookup values fin_match napps fold_left map];rewrite ?lift_closed_zero;reflexivity.
Qed.
Lemma spine_equiv(f g:closed_term)xs:f =ᵝ g ->use f xs =ᵝ use g xs.
Proof.
 revert f g;induction xs as[|x xs IH];intros f g H;cbn[use NamedBeta.NamedBeta.apply_spine];
 [exact H|apply IH,beta_app;[exact H|reflexivity]].
Qed.
Fixpoint steps n(d dg dp k x gx px:closed_term):closed_term:=match n with
 |0=>use k[x;gx;px]
 |S n=>steps n d dg dp k(use d[x;gx])(use dg[x;gx])(use dp[x;gx;px])
 end.
Theorem repeated_transform n R P d dg dp k x gx px:
 use(repeat_action(Action R P d dg dp)k n)[x;gx;px] =ᵝ steps n d dg dp k x gx px.
Proof.
 revert x gx px;induction n as[|n IH];intros x gx px;cbn[repeat_action steps];[reflexivity|].
 transitivity(use(repeat_action(Action R P d dg dp)k n)
  [use d[x;gx];use dg[x;gx];use dp[x;gx;px]]);[apply transform_beta|apply IH].
Qed.
Theorem tower_execution h R P d dg dp k x gx px:
 use(Iter tower(Kont R P)(Action R P d dg dp)(qnat h)(qnat(Bounds.tower h 2))
  (tower_witness h)k)[x;gx;px] =ᵝ steps(Bounds.tower h 2)d dg dp k x gx px.
Proof.
 transitivity(use(repeat_action(Action R P d dg dp)k(Bounds.tower h 2))[x;gx;px]);
 [apply spine_equiv,tower_iteration_count|apply repeated_transform].
Qed.
Theorem loop_execution h R P d dg dp k x gx px:
 use loop[R;P;d;dg;dp;qnat h;qnat(Bounds.tower h 2);tower_witness h;k;x;gx;px] =ᵝ
 steps(Bounds.tower h 2)d dg dp k x gx px.
Proof. eapply beta_trans;[apply loop_beta|apply tower_execution]. Qed.
Theorem padded_tower_execution h allowance R P d dg dp k x gx px:
 use(Iter tower(Kont R P)(Action R P d dg dp)(qnat h)(qnat(Bounds.tower h 2))
  (tower_witness h)(repeat_action(Action R P d dg dp)k allowance))[x;gx;px] =ᵝ
 steps(Bounds.tower h 2+allowance)d dg dp k x gx px.
Proof.
 transitivity(use(repeat_action(Action R P d dg dp)k(Bounds.tower h 2+allowance))[x;gx;px]);
 [apply spine_equiv,padded_tower_iteration_count|apply repeated_transform].
Qed.
End PositiveNormalizationContinuationRealization.
Print Assumptions PositiveNormalizationContinuationRealization.continuation_application.
Print Assumptions PositiveNormalizationContinuationRealization.action_application.
Print Assumptions PositiveNormalizationContinuationRealization.transform_beta.
Print Assumptions PositiveNormalizationContinuationRealization.loop_beta.
Print Assumptions PositiveNormalizationContinuationRealization.repeated_transform.
Print Assumptions PositiveNormalizationContinuationRealization.tower_execution.
Print Assumptions PositiveNormalizationContinuationRealization.loop_execution.
Print Assumptions PositiveNormalizationContinuationRealization.padded_tower_execution.
