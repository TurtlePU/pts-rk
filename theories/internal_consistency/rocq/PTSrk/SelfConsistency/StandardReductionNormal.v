(** Deterministic full normal-order execution of annotated standard data.
    No typing, source-admission or normalization theorem is used. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StandardReduction StandardReductionSteps.

Module StandardReductionNormal.
Import StandardReduction.StandardReduction StandardReductionSteps.StandardReductionSteps.

Lemma normal_none n (t : Term nat n) : normalb t=true -> RkEval.normal_step t=None.
Proof.
  intro H; destruct (RkEval.normal_step t) as [u|] eqn:E; [|reflexivity].
  exfalso; exact (normalb_sound t H u (RkEval.normal_step_sound t u E)).
Qed.

Lemma head_is_normal n (t u : Term nat n) :
  RkEval.head_step t=Some u -> RkEval.normal_step t=Some u.
Proof.
  revert u; induction t; intros u E; try discriminate.
  destruct t1; try discriminate.
  - exact E.
  - change (option_map (fun f=>app f t2) (RkEval.head_step (app t1_1 t1_2))=Some u) in E.
    destruct (RkEval.head_step (app t1_1 t1_2)) as [f|] eqn:EF; try discriminate.
    inversion E; subst u.
    change (match RkEval.normal_step (app t1_1 t1_2) with
      | Some g=>Some (app g t2) | None=>option_map (app (app t1_1 t1_2)) (RkEval.normal_step t2) end=Some (app f t2)).
    now rewrite (IHt1 _ eq_refl).
Qed.

Lemma normal_step_application n (f u : Term nat n) : isLambda f=false ->
  RkEval.normal_step (app f u)=match RkEval.normal_step f with
  | Some g=>Some (app g u) | None=>option_map (app f) (RkEval.normal_step u) end.
Proof. destruct f; intro E; try reflexivity; discriminate. Qed.

Lemma head_front n t u (h : @Head n t u) :
  (t=u /\ head_count h=0) \/
  exists v (q : Head v u), RkEval.head_step t=Some v /\ head_count h=S (head_count q).
Proof. destruct h; [left; split; reflexivity | right; eexists _,h; split; [eassumption | reflexivity]]. Qed.

Lemma head_stuck n t u (h : @Head n t u) :
  RkEval.head_step t=None -> t=u /\ head_count h=0.
Proof. destruct h; intro E; [split; reflexivity | congruence]. Qed.

Lemma lambda_stays n t u (p : @Std n t u) : isLambda t=true -> isLambda u=true.
Proof.
  destruct p; intro E; try reflexivity;
    assert (H : RkEval.head_step t=None) by (destruct t; try discriminate; reflexivity);
    destruct (head_stuck _ _ _ h H) as [Et _]; subst t; discriminate.
Qed.

Lemma not_lambda_back n t u (p : @Std n t u) : isLambda u=false -> isLambda t=false.
Proof. intro E; destruct (isLambda t) eqn:Et; [pose proof (lambda_stays _ _ _ p Et); congruence | reflexivity]. Qed.

Theorem progress n t u (p : @Std n t u) : normalb u=true ->
  (normalb t=true /\ t=u /\ count p=0) \/
  exists v (q : Std v u), RkEval.normal_step t=Some v /\ count p=S (count q).
Proof.
  induction p as [n t i h|n t i h|n t A B C D h pa IHa pb IHb|
    n t A b C d h pa IHa pb IHb|n t f u g v h pf IHf pu IHu]; intro HN; pose proof HN as Hwhole;
    destruct (head_front _ _ _ h) as [[Et HC]|[s [q [ES HC]]]].
  - subst t; left; repeat split; try reflexivity; exact HC.
  - right; exists s,(std_sort _ _ q); split; [apply head_is_normal,ES | exact HC].
  - subst t; left; repeat split; try reflexivity; exact HC.
  - right; exists s,(std_var _ _ q); split; [apply head_is_normal,ES | exact HC].
  - subst t; apply andb_true_iff in HN as [HA HB].
    destruct (IHa HA) as [[NA [EA CA]]|[a' [qa [SA CA]]]].
    + destruct (IHb HB) as [[NB [EB CB]]|[b' [qb [SB CB]]]].
      * left; subst A B; split; [exact Hwhole | split; [reflexivity | cbn [count]; lia]].
      * right; exists (Π A b'),(std_pi _ _ _ _ _ (head_refl _) pa qb).
        split; [cbn [RkEval.normal_step]; rewrite (normal_none _ _ NA),SB; reflexivity | cbn [count head_count]; lia].
    + right; exists (Π a' B),(std_pi _ _ _ _ _ (head_refl _) qa pb).
      split; [cbn [RkEval.normal_step]; now rewrite SA | cbn [count head_count]; lia].
  - right; exists s,(std_pi _ _ _ _ _ q pa pb).
    split; [apply head_is_normal,ES | cbn [count]; lia].
  - subst t; apply andb_true_iff in HN as [HA HB].
    destruct (IHa HA) as [[NA [EA CA]]|[a' [qa [SA CA]]]].
    + destruct (IHb HB) as [[NB [EB CB]]|[b' [qb [SB CB]]]].
      * left; subst A b; split; [exact Hwhole | split; [reflexivity | cbn [count]; lia]].
      * right; exists (lam A b'),(std_lam _ _ _ _ _ (head_refl _) pa qb).
        split; [cbn [RkEval.normal_step]; rewrite (normal_none _ _ NA),SB; reflexivity | cbn [count head_count]; lia].
    + right; exists (lam a' b),(std_lam _ _ _ _ _ (head_refl _) qa pb).
      split; [cbn [RkEval.normal_step]; now rewrite SA | cbn [count head_count]; lia].
  - right; exists s,(std_lam _ _ _ _ _ q pa pb).
    split; [apply head_is_normal,ES | cbn [count]; lia].
  - subst t; apply andb_true_iff in HN as [HN HL]; apply andb_true_iff in HN as [HF HU].
    apply negb_true_iff in HL; pose proof (not_lambda_back _ _ _ pf HL) as LF.
    destruct (IHf HF) as [[NF [EF CF]]|[f' [qf [SF CF]]]].
    + destruct (IHu HU) as [[NU [EU CU]]|[u' [qu [SU CU]]]].
      * left; subst f u; split; [exact Hwhole | split; [reflexivity | cbn [count]; lia]].
      * right; exists (app f u'),(std_app _ _ _ _ _ (head_refl _) pf qu).
        split; [rewrite (normal_step_application _ _ _ LF),(normal_none _ _ NF),SU; reflexivity | cbn [count head_count]; lia].
    + right; exists (app f' u),(std_app _ _ _ _ _ (head_refl _) qf pu).
      split; [rewrite (normal_step_application _ _ _ LF),SF; reflexivity | cbn [count head_count]; lia].
  - right; exists s,(std_app _ _ _ _ _ q pf pu).
    split; [apply head_is_normal,ES | cbn [count]; lia].
Qed.

Theorem normal_target_exec fuel : forall n t u (p : @Std n t u),
  normalb u=true -> count p<=fuel -> RkEval.normalize fuel t=RkEval.Finished u.
Proof.
  induction fuel as [|fuel IH]; intros n t u p HN HK;
    destruct (progress _ _ _ p HN) as [[NT [Et EC]]|[v [q [ES EC]]]].
  - subst t; cbn [RkEval.normalize RkEval.run_steps]; now rewrite (normal_none _ _ NT).
  - lia.
  - subst t; cbn [RkEval.normalize RkEval.run_steps]; now rewrite (normal_none _ _ NT).
  - cbn [RkEval.normalize RkEval.run_steps]; rewrite ES; apply (IH _ _ _ q HN); lia.
Qed.

End StandardReductionNormal.
Print Assumptions StandardReductionNormal.progress.
Print Assumptions StandardReductionNormal.normal_target_exec.
