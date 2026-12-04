(** Pull a normal-order step to the start of finite standard reduction.
    Quantitative annotated counterpart of the standardization strip argument. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Reduction.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  StandardReduction StandardReductionSteps StandardReductionNormal.

Module StandardReductionPullback.
Import NativeProofCodes.NativeProofCodes StandardReduction.StandardReduction
  StandardReductionSteps.StandardReductionSteps StandardReductionNormal.StandardReductionNormal.

Lemma none_normal n (t : Term nat n) : RkEval.normal_step t=None -> normalb t=true.
Proof.
  induction t; intro H; cbn [RkEval.normal_step] in H; cbn [normalb]; try reflexivity.
  - destruct (RkEval.normal_step t1) eqn:E1; try discriminate.
    destruct (RkEval.normal_step t2) eqn:E2; cbn in H; try discriminate.
    rewrite (IHt1 eq_refl),(IHt2 eq_refl); reflexivity.
  - destruct (RkEval.normal_step t1) eqn:E1; try discriminate.
    destruct (RkEval.normal_step t2) eqn:E2; cbn in H; try discriminate.
    rewrite (IHt1 eq_refl),(IHt2 eq_refl); reflexivity.
  - assert (HL : isLambda t1=false) by (destruct t1; try reflexivity; discriminate H).
    assert (E : (match RkEval.normal_step t1 with Some f=>Some (app f t2)
      | None=>option_map (app t1) (RkEval.normal_step t2) end)=None).
    { destruct t1; try exact H; discriminate H. }
    destruct (RkEval.normal_step t1) eqn:E1; try discriminate E.
    destruct (RkEval.normal_step t2) eqn:E2; cbn in E; try discriminate.
    rewrite (IHt1 eq_refl),(IHt2 eq_refl),HL; reflexivity.
Qed.

Lemma after_normal n (u v : Term nat n) : RkEval.normal_step u=Some v ->
  forall t (p : Std t u), exists q : Std t v, count q<=1+nodes u*count p.
Proof.
  intros E t p; destruct (step_code_complete _ _ (RkEval.normal_step_sound _ _ E)) as [s [ES ET]].
  subst u v; destruct (after_step _ s t p) as [q HQ]; exists q; exact HQ.
Qed.

Definition front {n t u} (p : @Std n t u) : nat :=
  match p with
  | std_sort _ _ h | std_var _ _ h | std_pi _ _ _ _ _ h _ _
  | std_lam _ _ _ _ _ h _ _ | std_app _ _ _ _ _ h _ _ => head_count h
  end.

Lemma zero_head n t u (h : @Head n t u) : head_count h=0 -> t=u.
Proof. destruct h; intro E; [reflexivity | discriminate]. Qed.

Lemma pop_front n t u (p : @Std n t u) : 0<front p ->
  exists v (q : Std v u), RkEval.normal_step t=Some v /\ count p=S (count q).
Proof.
  destruct p; cbn [front]; intro HP;
    destruct (head_front _ _ _ h) as [[Et HC]|[w [q [ES HC]]]]; try lia.
  - exists w,(std_sort _ _ q); split; [apply head_is_normal,ES | exact HC].
  - exists w,(std_var _ _ q); split; [apply head_is_normal,ES | exact HC].
  - exists w,(std_pi _ _ _ _ _ q p1 p2); split; [apply head_is_normal,ES | cbn [count]; lia].
  - exists w,(std_lam _ _ _ _ _ q p1 p2); split; [apply head_is_normal,ES | cbn [count]; lia].
  - exists w,(std_app _ _ _ _ _ q p1 p2); split; [apply head_is_normal,ES | cbn [count]; lia].
Qed.

Lemma positive_pullback n t u v (p : @Std n t u) :
  0<front p -> RkEval.normal_step u=Some v ->
  exists s (q : Std s v), RkEval.normal_step t=Some s /\ count q<=1+nodes u*count p.
Proof.
  intros HP ES; destruct (pop_front _ _ _ p HP) as [s [r [ET EC]]].
  destruct (after_normal _ _ _ ES _ r) as [q HQ].
  exists s,q; split; [exact ET | nia].
Qed.

Lemma beta_pullback n t A b u (p : @Std n t (app (lam A b) u)) : front p=0 ->
  exists s (q : Std s (subst b u)), RkEval.normal_step t=Some s /\
    count q<=1+nodes (app (lam A b) u)*count p.
Proof.
  dependent elimination p as [std_app t f0 u0 g v h pf pu]; intro HZ.
  cbn [front] in HZ; pose proof (zero_head _ _ _ h HZ); subst t.
  dependent elimination pf as [std_lam f0 A0 b0 C d hf pa pb].
  destruct (head_front _ _ _ hf) as [[EF CF]|[f' [qf [SF CF]]]].
  - subst f0; exists (subst b0 u0),(substituted pb pu); split; [reflexivity |].
    pose proof (substituted_count _ _ _ _ _ pb pu); cbn [nodes count]; nia.
  - pose (r := std_app _ _ _ _ _ (head_refl _) (std_lam _ _ _ _ _ qf pa pb) pu).
    destruct (contract _ _ _ _ _ r) as [q HQ].
    exists (app f' u0),q; split.
    + apply head_is_normal,head_step_application,SF.
    + unfold r in HQ; cbn [count head_count nodes] in *; nia.
Qed.

Theorem pullback n (u : Term nat n) : forall v, RkEval.normal_step u=Some v ->
  forall t (p : Std t u), exists s (q : Std s v),
    RkEval.normal_step t=Some s /\ count q<=1+nodes u*count p.
Proof.
  induction u as [n i|n A IHA B IHB|n i|n A IHA b IHb|n f IHf u IHu];
    intros v ES t p; try discriminate;
    destruct (Nat.eq_dec (front p) 0) as [HZ|HZ].
  all: try solve [eapply positive_pullback; [lia | exact ES]].
  - dependent elimination p as [std_pi t A0 B0 C D h pa pb].
    cbn [front] in HZ; pose proof (zero_head _ _ _ h HZ); subst t.
    cbn [RkEval.normal_step] in ES.
    destruct (RkEval.normal_step C) as [C'|] eqn:EC.
    + inversion ES; subst v; destruct (IHA _ eq_refl _ pa) as [a' [qa [SA CA]]].
      exists (Π a' B0),(std_pi _ _ _ _ _ (head_refl _) qa pb); split.
      * cbn [RkEval.normal_step]; now rewrite SA.
      * cbn [count head_count nodes]; nia.
    + destruct (RkEval.normal_step D) as [D'|] eqn:ED; try discriminate.
      inversion ES; subst v; pose proof (none_normal _ _ EC) as NC.
      destruct (progress _ _ _ pa NC) as [[NA [EA CA]]|[a' [qa [SA CA]]]].
      * destruct (IHB _ eq_refl _ pb) as [b' [qb [SB CB]]].
        exists (Π A0 b'),(std_pi _ _ _ _ _ (head_refl _) pa qb); split.
        -- cbn [RkEval.normal_step]; rewrite (normal_none _ _ NA),SB; reflexivity.
        -- cbn [count head_count nodes]; nia.
      * destruct (after_normal _ _ _ ED _ pb) as [qb CB].
        exists (Π a' B0),(std_pi _ _ _ _ _ (head_refl _) qa qb); split.
        -- cbn [RkEval.normal_step]; now rewrite SA.
        -- cbn [count head_count nodes]; nia.
  - dependent elimination p as [std_lam t A0 b0 C d h pa pb].
    cbn [front] in HZ; pose proof (zero_head _ _ _ h HZ); subst t.
    cbn [RkEval.normal_step] in ES.
    destruct (RkEval.normal_step C) as [C'|] eqn:EC.
    + inversion ES; subst v; destruct (IHA _ eq_refl _ pa) as [a' [qa [SA CA]]].
      exists (lam a' b0),(std_lam _ _ _ _ _ (head_refl _) qa pb); split.
      * cbn [RkEval.normal_step]; now rewrite SA.
      * cbn [count head_count nodes]; nia.
    + destruct (RkEval.normal_step d) as [d'|] eqn:ED; try discriminate.
      inversion ES; subst v; pose proof (none_normal _ _ EC) as NC.
      destruct (progress _ _ _ pa NC) as [[NA [EA CA]]|[a' [qa [SA CA]]]].
      * destruct (IHb _ eq_refl _ pb) as [b' [qb [SB CB]]].
        exists (lam A0 b'),(std_lam _ _ _ _ _ (head_refl _) pa qb); split.
        -- cbn [RkEval.normal_step]; rewrite (normal_none _ _ NA),SB; reflexivity.
        -- cbn [count head_count nodes]; nia.
      * destruct (after_normal _ _ _ ED _ pb) as [qb CB].
        exists (lam a' b0),(std_lam _ _ _ _ _ (head_refl _) qa qb); split.
        -- cbn [RkEval.normal_step]; now rewrite SA.
        -- cbn [count head_count nodes]; nia.
  - destruct (isLambda f) eqn:LF.
    + destruct f; try discriminate LF; inversion ES; subst v; exact (beta_pullback _ _ _ _ _ p HZ).
    + rewrite (normal_step_application _ _ _ LF) in ES.
      dependent elimination p as [std_app t f0 u0 g v0 h pf pu].
      cbn [front] in HZ; pose proof (zero_head _ _ _ h HZ); subst t.
      pose proof (not_lambda_back _ _ _ pf LF) as LF0.
      destruct (RkEval.normal_step g) as [g'|] eqn:EG.
      * inversion ES; subst v; destruct (IHf _ eq_refl _ pf) as [f' [qf [SF CF]]].
        exists (app f' u0),(std_app _ _ _ _ _ (head_refl _) qf pu); split.
        -- rewrite (normal_step_application _ _ _ LF0),SF; reflexivity.
        -- cbn [count head_count nodes]; nia.
      * destruct (RkEval.normal_step v0) as [v'|] eqn:EV; try discriminate.
        inversion ES; subst v; pose proof (none_normal _ _ EG) as NG.
        destruct (progress _ _ _ pf NG) as [[NF [EF CF]]|[f' [qf [SF CF]]]].
        -- destruct (IHu _ eq_refl _ pu) as [u' [qu [SU CU]]].
           exists (app f0 u'),(std_app _ _ _ _ _ (head_refl _) pf qu); split.
           ++ rewrite (normal_step_application _ _ _ LF0),(normal_none _ _ NF),SU; reflexivity.
           ++ cbn [count head_count nodes]; nia.
        -- destruct (after_normal _ _ _ EV _ pu) as [qu CU].
           exists (app f' u0),(std_app _ _ _ _ _ (head_refl _) qf qu); split.
           ++ rewrite (normal_step_application _ _ _ LF0),SF; reflexivity.
           ++ cbn [count head_count nodes]; nia.
Qed.

End StandardReductionPullback.
Print Assumptions StandardReductionPullback.pullback.
