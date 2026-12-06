(** Bounds closed under all original reducts expose normalized domain proofs
    hidden by lean memory. They therefore bound complete raw auxiliary data. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction Congruence AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Bounds Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  MemoryFieldCoverage MemoryScopeCoverage PositiveNormalizationReadback NormalizationReadbackScripts
  NormalTypeSubstitutionReadback NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeReduction
  NormalizedTypingMemory NormalizedLeanMemory NormalizedScopeFields NormalizedRawMemoryReduction.
Module NormalizedRawFieldCompletion.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  MemoryFieldCoverage.MemoryFieldCoverage MemoryScopeCoverage.MemoryScopeCoverage
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedScopeFields.NormalizedScopeFields
  NormalizedRawMemoryReduction.NormalizedRawMemoryReduction.

Definition Rebound {n} (G:Ctx nat n) t F K:Prop:=forall u U (Q:typ G u U),
  reduces_to nat n t u ->fields (lean Q)<=F /\ scopes (lean Q)<=K.
Lemma rebound_here n (G:Ctx nat n) t T (P:typ G t T) F K:
  Rebound G t F K ->fields (lean P)<=F /\ scopes (lean P)<=K.
Proof. intro H;apply H;constructor. Qed.
Lemma rebound_after n (G:Ctx nat n) t u F K:Rebound G t F K ->reduces_to nat n t u ->Rebound G u F K.
Proof. intros H HR v V Q HV;apply H;eapply rtc_trans;eassumption. Qed.
Lemma rebound_roots n (G:Ctx nat n) t T (P:typ G t T) F K:
  Rebound G t F K ->nodes t<=F /\ nodes T<=F /\ n<=K.
Proof.
  intro H;destruct (rebound_here _ _ _ _ P _ _ H) as [HF HK].
  pose proof (NormalizedLeanMemory.NormalizedLeanMemory.root_field _ _ _ _ P).
  pose proof (type_field _ _ _ _ P);pose proof (root_scope _ (lean P));lia.
Qed.

Lemma product_left n (G:Ctx nat n) Ann B T (P:typ G (Π Ann B) T) F K:
  Rebound G (Π Ann B) F K ->Rebound G Ann F K.
Proof.
  intros H v V Q HR.
  assert (HP:reduces_to nat n (Π Ann B) (Π v B)) by (apply Π_cong_l;exact HR).
  destruct (steps_preserve _ _ _ HP _ _ P) as [P'].
  pose proof (H _ _ P' HP) as [HF HK].
  dependent elimination P' as [typ_product G v B A da a b Pv ER PB].
  rewrite (lean_unique _ _ _ _ _ Q Pv);cbn [lean fields] in HF;cbn [lean scopes] in HK.
  repeat rewrite Nat.max_lub_iff in HF;repeat rewrite Nat.max_lub_iff in HK;tauto.
Qed.
Lemma product_right n (G:Ctx nat n) Ann B T A da (P:typ G (Π Ann B) T) F K:
  readN Ann da=Some A ->Rebound G (Π Ann B) F K ->Rebound (G&A) B F K.
Proof.
  intros EA H v V Q HR.
  assert (HP:reduces_to nat n (Π Ann B) (Π Ann v)) by (apply Π_cong_r;exact HR).
  destruct (steps_preserve _ _ _ HP _ _ P) as [P'].
  pose proof (H _ _ P' HP) as [HF HK].
  dependent elimination P' as [typ_product G Ann v A' da' a b PAnn ER Pv].
  assert (E:A=A') by (eapply (proj1 script_unique);[exact EA|exact ER]);subst A'.
  rewrite (lean_unique _ _ _ _ _ Q Pv);cbn [lean fields] in HF;cbn [lean scopes] in HK.
  repeat rewrite Nat.max_lub_iff in HF;repeat rewrite Nat.max_lub_iff in HK;tauto.
Qed.
Lemma lambda_left n (G:Ctx nat n) Ann t T (P:typ G (lam Ann t) T) F K:
  Rebound G (lam Ann t) F K ->Rebound G Ann F K.
Proof.
  intros H v V Q HR.
  assert (HP:reduces_to nat n (lam Ann t) (lam v t)) by (apply λ_cong_l;exact HR).
  destruct (steps_preserve _ _ _ HP _ _ P) as [P'].
  pose proof (H _ _ P' HP) as [HF HK].
  dependent elimination P' as [typ_lambda G v t A B da a b Pv ER PA PB HNB Pt].
  rewrite (lean_unique _ _ _ _ _ Q Pv);cbn [lean fields] in HF;cbn [lean scopes] in HK.
  repeat rewrite Nat.max_lub_iff in HF;repeat rewrite Nat.max_lub_iff in HK;tauto.
Qed.
Lemma lambda_right n (G:Ctx nat n) Ann t T A da (P:typ G (lam Ann t) T) F K:
  readN Ann da=Some A ->Rebound G (lam Ann t) F K ->Rebound (G&A) t F K.
Proof.
  intros EA H v V Q HR.
  assert (HP:reduces_to nat n (lam Ann t) (lam Ann v)) by (apply λ_cong_r;exact HR).
  destruct (steps_preserve _ _ _ HP _ _ P) as [P'].
  pose proof (H _ _ P' HP) as [HF HK].
  dependent elimination P' as [typ_lambda G Ann v A' B da' a b PAnn ER PA PB HNB Pv].
  assert (E:A=A') by (eapply (proj1 script_unique);[exact EA|exact ER]);subst A'.
  rewrite (lean_unique _ _ _ _ _ Q Pv);cbn [lean fields] in HF;cbn [lean scopes] in HK.
  repeat rewrite Nat.max_lub_iff in HF;repeat rewrite Nat.max_lub_iff in HK;tauto.
Qed.
Lemma application_left n (G:Ctx nat n) f u T (P:typ G (app f u) T) F K:
  Rebound G (app f u) F K ->Rebound G f F K.
Proof.
  intros H v V Q HR.
  assert (HP:reduces_to nat n (app f u) (app v u)) by (apply app_cong_l;exact HR).
  destruct (steps_preserve _ _ _ HP _ _ P) as [P'].
  pose proof (H _ _ P' HP) as [HF HK].
  dependent elimination P' as [typ_application G v u A B C du U a b dc Pv Pu PUN PA PB PC HNC ER EC].
  rewrite (lean_unique _ _ _ _ _ Q Pv);cbn [lean fields] in HF;cbn [lean scopes] in HK.
  repeat rewrite Nat.max_lub_iff in HF;repeat rewrite Nat.max_lub_iff in HK;tauto.
Qed.
Lemma application_right n (G:Ctx nat n) f u T (P:typ G (app f u) T) F K:
  Rebound G (app f u) F K ->Rebound G u F K.
Proof.
  intros H v V Q HR.
  assert (HP:reduces_to nat n (app f u) (app f v)) by (apply app_cong_r;exact HR).
  destruct (steps_preserve _ _ _ HP _ _ P) as [P'].
  pose proof (H _ _ P' HP) as [HF HK].
  dependent elimination P' as [typ_application G f v A B C du U a b dc Pf Pv PUN PA PB PC HNC ER EC].
  rewrite (lean_unique _ _ _ _ _ Q Pv);cbn [lean fields] in HF;cbn [lean scopes] in HK.
  repeat rewrite Nat.max_lub_iff in HF;repeat rewrite Nat.max_lub_iff in HK;tauto.
Qed.

Lemma normal_complete n (G:Ctx nat n) t T (P:typ G t T) (W:wf G) F K:
  normalb t=true ->context_fields W<=F ->context_scopes W<=K ->
  fields (lean P)<=F ->scopes (lean P)<=K ->typing_fields P<=F /\ typing_scopes P<=K.
Proof.
  intros H HW HK HF HS;split.
  - exact (NormalizedLeanMemory.NormalizedLeanMemory.complete_fields _ _ _ _ P H W F HW HF).
  - exact (NormalizedScopeFields.NormalizedScopeFields.complete_scopes _ _ _ _ P H W K HK HS).
Qed.

Definition CompleteSpec {n} (G:Ctx nat n) t T (P:typ G t T):Prop:=
  forall (W:wf G) F K,context_fields W<=F ->context_scopes W<=K ->Rebound G t F K ->
  typing_fields P<=F /\ typing_scopes P<=K.
Ltac finish_complete :=
  split;cbn [typing_fields typing_scopes];repeat rewrite Nat.max_lub_iff;tauto.

Theorem complete:forall n (G:Ctx nat n) t T (P:typ G t T),CompleteSpec G t T P.
Proof.
  assert (H:(forall n (G:Ctx nat n),wf G->True) /\
    (forall n (G:Ctx nat n) t T (P:typ G t T),CompleteSpec G t T P)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros n G i V IV W F K HW HK HAll.
      destruct (rebound_roots _ _ _ _ (typ_sort G i V) _ _ HAll) as [Ht [HT Hn]].
      cbn [typing_fields typing_scopes];rewrite (context_equal _ _ V W),
        (NormalizedScopeFields.NormalizedScopeFields.actual_context _ _ V W).
      repeat rewrite Nat.max_lub_iff;tauto.
    - intros n G i V IV W F K HW HK HAll.
      destruct (rebound_roots _ _ _ _ (typ_variable G i V) _ _ HAll) as [Ht [HT Hn]].
      cbn [typing_fields typing_scopes];rewrite (context_equal _ _ V W),
        (NormalizedScopeFields.NormalizedScopeFields.actual_context _ _ V W).
      repeat rewrite Nat.max_lub_iff;tauto.
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB W F K HW HK HAll.
      pose (P:=typ_product G Ann B A da a b PAnn HR PB).
      destruct (rebound_roots _ _ _ _ P _ _ HAll) as [Ht [HT Hn]].
      pose proof (product_left _ _ _ _ _ P _ _ HAll) as HLeft.
      pose proof (product_right _ _ _ _ _ _ _ P _ _ HR HAll) as HRight.
      destruct (rebound_roots _ _ _ _ PB _ _ HRight) as [_ [_ HSn]].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
      destruct (readback_preserves _ _ _ _ _ _ PAnn HR) as [PN].
      destruct (HLeft _ _ PN (readback_reduces _ _ _ _ HR)) as [HNF HNK].
      assert (HA:nodes A<=F) by (eapply Nat.le_trans;[apply (NormalizedLeanMemory.NormalizedLeanMemory.root_field _ _ _ _ PN)|exact HNF]).
      destruct (normal_complete _ _ _ _ PN W F K HNA HW HK HNF HNK) as [HFN HKN].
      pose (WL:=wf_extend G A a PN HNA).
      assert (HWF:context_fields WL<=F) by exact HFN.
      assert (HWK:context_scopes WL<=K) by (unfold WL;cbn [context_scopes];apply Nat.max_lub;assumption).
      destruct (IHAnn W F K HW HK HLeft) as [HFAnn HKAnn].
      destruct (IHB WL F K HWF HWK HRight) as [HFB HKB].
      finish_complete.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt W F K HW HK HAll.
      pose (P:=typ_lambda G Ann t A B da a b PAnn HR PA PB HNB Pt).
      destruct (rebound_roots _ _ _ _ P _ _ HAll) as [Ht [HT Hn]].
      destruct (rebound_here _ _ _ _ P _ _ HAll) as [HF HS].
      unfold P in HF,HS;cbn [lean fields] in HF;cbn [lean scopes] in HS;
        repeat rewrite Nat.max_lub_iff in HF;repeat rewrite Nat.max_lub_iff in HS.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
      destruct (normal_complete _ _ _ _ PA W F K HNA HW HK ltac:(tauto) ltac:(tauto)) as [HFA HKA].
      assert (HSB:scopes (lean PB)<=K) by tauto.
      assert (HSn:S n<=K) by (pose proof (root_scope _ (lean PB));lia).
      pose (WL:=wf_extend G A a PA HNA).
      assert (HWF:context_fields WL<=F) by exact HFA.
      assert (HWK:context_scopes WL<=K) by (unfold WL;cbn [context_scopes];apply Nat.max_lub;assumption).
      destruct (normal_complete _ _ _ _ PB WL F K HNB HWF HWK ltac:(tauto) HSB) as [HFB HKB].
      pose proof (lambda_left _ _ _ _ _ P _ _ HAll) as HLeft.
      pose proof (lambda_right _ _ _ _ _ _ _ P _ _ HR HAll) as HRight.
      destruct (IHAnn W F K HW HK HLeft) as [HFAnn HKAnn].
      destruct (IHt WL F K HWF HWK HRight) as [HFt HKt].
      finish_complete.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC W F K HW HK HAll.
      pose (P:=typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC HR EC).
      destruct (rebound_roots _ _ _ _ P _ _ HAll) as [Ht [HT Hn]].
      destruct (rebound_here _ _ _ _ P _ _ HAll) as [HF HS].
      unfold P in HF,HS;cbn [lean fields] in HF;cbn [lean scopes] in HS;
        repeat rewrite Nat.max_lub_iff in HF;repeat rewrite Nat.max_lub_iff in HS.
      pose proof (type_normal _ _ _ _ PU) as HNA.
      pose proof (type_normal _ _ _ _ PF) as HNAB;apply andb_true_iff in HNAB as [_ HNB].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNU.
      destruct (normal_complete _ _ _ _ PA W F K HNA HW HK ltac:(tauto) ltac:(tauto)) as [HFA HKA].
      assert (HSB:scopes (lean PB)<=K) by tauto.
      assert (HSn:S n<=K) by (pose proof (root_scope _ (lean PB));lia).
      pose (WL:=wf_extend G A a PA HNA).
      assert (HWF:context_fields WL<=F) by exact HFA.
      assert (HWK:context_scopes WL<=K) by (unfold WL;cbn [context_scopes];apply Nat.max_lub;assumption).
      destruct (normal_complete _ _ _ _ PB WL F K HNB HWF HWK ltac:(tauto) HSB) as [HFB HKB].
      destruct (normal_complete _ _ _ _ PC W F K HNC HW HK ltac:(tauto) ltac:(tauto)) as [HFC HKC].
      destruct (normal_complete _ _ _ _ PUN W F K HNU HW HK ltac:(tauto) ltac:(tauto)) as [HFUN HKUN].
      pose proof (application_left _ _ _ _ _ P _ _ HAll) as HLeft.
      pose proof (application_right _ _ _ _ _ P _ _ HAll) as HRight.
      destruct (IHF W F K HW HK HLeft) as [HFf HKf].
      destruct (IHU W F K HW HK HRight) as [HFu HKu].
      finish_complete.
  }
  exact (proj2 H).
Qed.

Theorem bounded_rebound n (G:Ctx nat n) t T (P:typ G t T) B:
  NormalizedLeanBudgets.NormalizedLeanBudgets.Bounded (lean P) B ->Rebound G t B (n+B).
Proof.
  intros HB u U Q HR;split;
    [exact (reduct_fields _ _ _ _ P _ _ Q B HB HR)|exact (reduct_scopes _ _ _ _ P _ _ Q B HB HR)].
Qed.
Theorem complete_reduct n (G:Ctx nat n) t T (P:typ G t T) u U (Q:typ G u U) (W:wf G) B:
  NormalizedLeanBudgets.NormalizedLeanBudgets.Bounded (lean P) B ->
  context_fields W<=B ->context_scopes W<=n+B ->reduces_to nat n t u ->
  typing_fields Q<=B /\ typing_scopes Q<=n+B.
Proof.
  intros HB HW HK HR;apply (complete _ _ _ _ Q W B (n+B) HW HK).
  eapply rebound_after;[apply (bounded_rebound _ _ _ _ P B),HB|exact HR].
Qed.

End NormalizedRawFieldCompletion.
Print Assumptions NormalizedRawFieldCompletion.product_right.
Print Assumptions NormalizedRawFieldCompletion.lambda_right.
Print Assumptions NormalizedRawFieldCompletion.application_right.
Print Assumptions NormalizedRawFieldCompletion.complete.
Print Assumptions NormalizedRawFieldCompletion.complete_reduct.
