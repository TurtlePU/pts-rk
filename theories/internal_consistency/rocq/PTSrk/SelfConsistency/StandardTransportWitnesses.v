(** Counted parallel paths have elementary standard-program witnesses.
    Sequentialization counts every original beta step; standardization also
    bounds the actual executable witness, including its head-step counters. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Reduction Confluence.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateConversionBounds
  CertificateParallelTraces PositiveNormalizationReductionProfile StandardReduction
  StandardReductionForward StandardReductionPrograms StandardWitnessBounds.

Module StandardTransportWitnesses.
Import CertificateConversionBounds.CertificateConversionBounds CertificateParallelTraces.CertificateParallelTraces
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  StandardReduction.StandardReduction StandardReductionForward.StandardReductionForward
  StandardReductionPrograms.StandardReductionPrograms StandardWitnessBounds.StandardWitnessBounds.

Theorem parallel_walk n (t u : Term nat n) : par_step nat n t u ->
  exists k,Steps k t u /\ k<=nodes t.
Proof.
  intro H; induction H.
  - exists 0; split; [constructor|lia].
  - destruct IHpar_step1 as [k [HK BK]],IHpar_step2 as [j [HJ BJ]].
    exists (k+j); split; [|cbn [nodes]; lia].
    eapply (binary_walk _ _ _ (@Π nat n)); [intros; constructor; assumption|intros; constructor; assumption|exact HK|exact HJ].
  - destruct IHpar_step1 as [k [HK BK]],IHpar_step2 as [j [HJ BJ]].
    exists (k+j); split; [|cbn [nodes]; lia].
    eapply (binary_walk _ _ _ (@lam nat n)); [intros; constructor; assumption|intros; constructor; assumption|exact HK|exact HJ].
  - destruct IHpar_step1 as [k [HK BK]],IHpar_step2 as [j [HJ BJ]].
    exists (k+j); split; [|cbn [nodes]; lia].
    eapply (binary_walk _ _ _ (@app nat n)); [intros; constructor; assumption|intros; constructor; assumption|exact HK|exact HJ].
  - destruct IHpar_step1 as [k [HK BK]],IHpar_step2 as [j [HJ BJ]].
    exists (k+j+1); split; [|cbn [nodes]; lia].
    eapply steps_append.
    + eapply (binary_walk _ _ _ (fun b x=>app (lam T b) x));
        [intros; constructor; constructor; assumption|intros; constructor; assumption|exact HK|exact HJ].
    + econstructor; [constructor|constructor].
Qed.

Theorem parallel_path_walk n k (t u : Term nat n) : path k t u ->
  exists j,Steps j t u /\ j<=k*tower k (nodes t).
Proof.
  intro H; induction H.
  - exists 0; split; [constructor|lia].
  - destruct (parallel_walk _ _ _ H) as [a [HA BA]],IHpath as [b [HB BB]].
    exists (a+b); split; [eapply steps_append; eassumption|].
    assert (HV : tower k (nodes u)<=tower (S k) (nodes t)).
    { rewrite <- tower_step; apply tower_monotone,parallel_nodes,H. }
    pose proof (tower_input (S k) (nodes t)); nia.
Qed.

Definition PrefixBound {n} k (t : Term nat n) M :=
  forall j v,Steps j t v -> j<=k -> nodes v<=M.

Lemma initial_bound n k (t : Term nat n) : PrefixBound k t (nodes t^(2^k)).
Proof. intros j v H Hj; eapply walk_nodes_mono; [exact H|reflexivity|exact Hj]. Qed.

Lemma prefix_tail n k (t v : Term nat n) M :
  step nat n t v -> PrefixBound (S k) t M -> PrefixBound k v M.
Proof. intros E H j u P Hj; apply (H (S j) u); [econstructor; eassumption|lia]. Qed.

Theorem standard_after_walk n k (t u : Term nat n) : Steps k t u ->
  forall M,PrefixBound k t M -> forall s (p : Std s t),
  exists q : Std s u,count q+1<=(M+2)^k*(count p+1).
Proof.
  intro H; induction H; intros M HM s p.
  - exists p; cbn [Nat.pow]; lia.
  - destruct (after_original _ _ _ H _ p) as [q HQ].
    destruct (IHSteps M (prefix_tail _ _ _ _ _ H HM) s q) as [r HR].
    pose proof (HM 0 t (steps_zero t) ltac:(lia)) as HT.
    exists r; rewrite Nat.pow_succ_r'; nia.
Qed.

Theorem walk_program n k (t u : Term nat n) : Steps k t u ->
  exists p,execute p t=Some u /\
    steps p+1<=(nodes t^(2^k)+2)^k /\
    code_size (encode p)<=5*nodes t^(2^k)+2*(nodes t^(2^k)+2)^k.
Proof.
  intro H; destruct (standard_after_walk _ _ _ _ H _ (initial_bound _ _ _) t (identity t)) as [p HP].
  rewrite identity_count in HP; rewrite Nat.mul_1_r in HP.
  exists (program_of_standard p); split; [apply standard_execution|].
  split; [now rewrite standard_steps|].
  pose proof (standard_code_size _ _ _ p); pose proof (walk_nodes _ _ _ _ H); lia.
Qed.

Corollary parallel_path_program n k (t u : Term nat n) : path k t u ->
  exists j p, j<=k*tower k (nodes t) /\ execute p t=Some u /\
    steps p+1<=(nodes t^(2^j)+2)^j /\
    code_size (encode p)<=5*nodes t^(2^j)+2*(nodes t^(2^j)+2)^j.
Proof.
  intro H; destruct (parallel_path_walk _ _ _ _ H) as [j [HJ BJ]].
  destruct (walk_program _ _ _ _ HJ) as [p HP]; exists j,p; auto.
Qed.

End StandardTransportWitnesses.
Print Assumptions StandardTransportWitnesses.parallel_walk.
Print Assumptions StandardTransportWitnesses.parallel_path_walk.
Print Assumptions StandardTransportWitnesses.initial_bound.
Print Assumptions StandardTransportWitnesses.prefix_tail.
Print Assumptions StandardTransportWitnesses.standard_after_walk.
Print Assumptions StandardTransportWitnesses.walk_program.
Print Assumptions StandardTransportWitnesses.parallel_path_program.
