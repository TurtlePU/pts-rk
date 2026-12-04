(** Bounded actual readback witnesses after arbitrary ORIGINAL reduction.
    Expansion fuel does not increase; the serialized weak script is bounded
    by an elementary expression in that fuel and the new subject's nodes. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization PositiveNormalizationReadback
  StandardReduction StandardReductionNormal StandardReductionPullback StandardReductionForward
  StandardReadback ReadbackScriptBounds.

Module ReadbackTransport.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationReadback.PositiveNormalizationReadback
  StandardReduction.StandardReduction StandardReductionNormal.StandardReductionNormal
  StandardReductionPullback.StandardReductionPullback StandardReductionForward.StandardReductionForward
  StandardReadback.StandardReadback ReadbackScriptBounds.ReadbackScriptBounds.

Lemma finished_normal fuel : forall n (t u : Term nat n),
  RkEval.normalize fuel t=RkEval.Finished u -> normalb u=true.
Proof.
  induction fuel as [|fuel IH]; intros n t u E; cbn [RkEval.normalize RkEval.run_steps] in E;
    destruct (RkEval.normal_step t) as [v|] eqn:ES; try discriminate.
  - inversion E; subst u; apply none_normal,ES.
  - exact (IH _ _ _ E).
  - inversion E; subst u; apply none_normal,ES.
Qed.

Lemma finished_budget fuel : forall n t u (p : @Std n t u), normalb u=true ->
  RkEval.normalize fuel t=RkEval.Finished u -> count p<=fuel.
Proof.
  induction fuel as [|fuel IH]; intros n t u p HN E;
    destruct (progress _ _ _ p HN) as [[NT [Et EC]]|[v [q [ES EC]]]].
  - lia.
  - cbn [RkEval.normalize RkEval.run_steps] in E; rewrite ES in E; discriminate.
  - lia.
  - cbn [RkEval.normalize RkEval.run_steps] in E; rewrite ES in E.
    pose proof (IH _ _ _ q HN E); lia.
Qed.

Theorem finished_script fuel n (t u : Term nat n) :
  RkEval.normalize fuel t=RkEval.Finished u ->
  exists d, readN t d=Some u /\ expansions d<=fuel /\
    code_size (encodeN d)<=cap (nodes t) fuel.
Proof.
  intro E; pose proof (finished_normal _ _ _ _ E) as HN.
  destruct (original_steps_standard _ _ _ (RkEval.normalize_sound _ _ _ E) _ (identity t)) as [p].
  pose proof (finished_budget _ _ _ _ p HN E) as HP.
  destruct (standard_readback _ _ _ p HN) as [d [ED CD]].
  destruct (proj1 trim_readback d n t) as [ET CT].
  exists (trim d); split; [now rewrite ET | split; [lia |]].
  eapply Nat.le_trans; [exact (proj1 trimmed_size _ _ _ _ ED) | apply cap_mono; lia].
Qed.

Theorem forward n t normal d u : readN t d=Some normal -> reduces_to nat n t u ->
  exists e, readN u e=Some normal /\ expansions e<=expansions d /\
    code_size (encodeN e)<=(8*nodes u)^(3^expansions d).
Proof.
  intros E HR; exact (finished_script _ _ _ _ (readback_reduction_fuel _ _ _ _ _ E HR)).
Qed.

Corollary forward_serialized n t normal d u : readN t d=Some normal -> reduces_to nat n t u ->
  exists e, readN u e=Some normal /\ expansions e<=code_size (encodeN d) /\
    code_size (encodeN e)<=(8*nodes u)^(3^code_size (encodeN d)).
Proof.
  intros E HR; destruct (forward _ _ _ _ _ E HR) as [e [EE [CE ME]]].
  pose proof (proj1 expansions_size d) as HD.
  exists e; split; [exact EE | split; [lia |]].
  eapply Nat.le_trans; [exact ME | apply cap_mono,HD].
Qed.

End ReadbackTransport.
Print Assumptions ReadbackTransport.finished_script.
Print Assumptions ReadbackTransport.forward.
Print Assumptions ReadbackTransport.forward_serialized.
