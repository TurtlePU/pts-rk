(** A complete bounded pullback witness list for readback transport through
    a counted original parallel path. Every list row is executable and checked;
    old readback expansion fuel remains an explicit input bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes PositiveNormalizationReadback
  PositiveNormalizationSyntaxBounds PositiveNormalizationReductionProfile StandardReadback
  CertificateConversionBounds StandardReduction StandardReductionPrograms StandardTransportWitnesses
  StandardPullbackTrace StandardWitnessEnvelopes.

Module ReadbackComparisonWitnesses.
Import PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile StandardReadback.StandardReadback
  CertificateConversionBounds.CertificateConversionBounds StandardReduction.StandardReduction
  StandardReductionPrograms.StandardReductionPrograms StandardTransportWitnesses.StandardTransportWitnesses
  StandardPullbackTrace.StandardPullbackTrace StandardWitnessEnvelopes.StandardWitnessEnvelopes.

Lemma finished_path fuel : forall n (t u : Term nat n),RkEval.normalize fuel t=RkEval.Finished u ->
  exists j,j<=fuel /\ NormalPath j t u.
Proof.
  induction fuel as [|fuel IH]; intros n t u E; cbn [RkEval.normalize RkEval.run_steps] in E;
    destruct (RkEval.normal_step t) as [v|] eqn:EV; try discriminate.
  - injection E as E; subst u; exists 0; split; [lia|constructor].
  - destruct (IH _ _ _ E) as [j [HJ HP]]; exists (S j); split; [lia|econstructor; eassumption].
  - injection E as E; subst u; exists 0; split; [lia|constructor].
Qed.

Theorem transport_trace n k (t v N : Term nat n) d h seed :
  path k t v -> readN t d=Some N -> encodingSize t<=seed -> k<=seed -> 5<=seed ->
  expansions d<=tower h seed ->
  exists j s p ps, NormalPath j v N /\ NormalPath j t s /\ execute p t=Some v /\
    check_trace t v ps=true /\ length ps=S j /\ j<=expansions d /\
    Forall (fun q=>steps q+1<=tower (h+k+57) (seed+19)) ps /\
    code_size (encode_trace ps)<=tower (h+k+57) (seed+19) /\
    code_size (encode p)<=tower (k+30) (seed+10).
Proof.
  intros Hpath HR HS HK HC HD.
  pose proof (nodes_encoding _ t) as Hnt.
  destruct (parallel_path_tower _ _ _ _ seed Hpath ltac:(lia) HK HC) as [p [EP [CP MP]]].
  destruct (execution_complete _ _ _ _ EP) as [q EQ].
  destruct (parallel_path_walk _ _ _ _ Hpath) as [l [HW HL]].
  pose proof (readback_reduction_fuel _ _ _ _ _ HR (steps_rtc _ _ _ _ HW)) as EN.
  destruct (finished_path _ _ _ _ EN) as [j [HJ HN]].
  destruct (bounded_pullback_trace _ _ _ _ HN _ q) as [s [ps [HP [HT [Hlen [HF HM]]]]]].
  set (T:=tower (h+k+30) (seed+10)).
  assert (Hv : nodes v<=T).
  { pose proof (path_nodes _ _ _ _ Hpath) as HV; unfold T.
    eapply Nat.le_trans; [exact HV|].
    eapply Nat.le_trans with (m:=tower k (seed+10)); [apply tower_monotone; lia|apply tower_height_monotone; lia]. }
  assert (Hj : j<=T).
  { unfold T; eapply Nat.le_trans; [eapply Nat.le_trans; [exact HJ|exact HD]|].
    eapply Nat.le_trans with (m:=tower h (seed+10)); [apply tower_monotone; lia|apply tower_height_monotone; lia]. }
  assert (Hq : count q<=T).
  { rewrite EQ; unfold T; eapply Nat.le_trans with (m:=tower (k+30) (seed+10));
      [lia|apply tower_height_monotone; lia]. }
  pose proof (trace_cap_tower (h+k+30) (seed+10) (nodes v) j (count q) ltac:(lia) Hv Hj Hq) as HB.
  replace (h+k+30+27) with (h+k+57) in HB by lia;
    replace (seed+10+9) with (seed+19) in HB by lia.
  destruct (trace_cap_dominates (nodes v) j (count q)) as [BC _].
  assert (HM' : code_size (encode_trace ps)<=trace_cap (nodes v) j (count q)).
  { unfold trace_cap,trace_counter; nia. }
  exists j,s,p,ps; split; [exact HN|]; split; [exact HP|]; split; [exact EP|].
  split; [exact HT|]; split; [exact Hlen|]; split; [exact HJ|]; split.
  - eapply Forall_impl with (P:=fun x=>steps x+1<=(nodes v^(2^j)+2)^j*(count q+1)); [|exact HF].
    intros x HX; unfold trace_counter in BC; lia.
  - split; lia.
Qed.

End ReadbackComparisonWitnesses.
Print Assumptions ReadbackComparisonWitnesses.finished_path.
Print Assumptions ReadbackComparisonWitnesses.transport_trace.
