(** The actual non-erasing pass lowers its auxiliary allowance. This uses
    normalized binder contexts and independently proved substitution safety. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeReduction ReadbackTransport
  NormalizedGradeSupport NormalizedOperationalRanks NormalizedRedexAllowance NormalizedGreedyDescent
  PositiveNormalizationMemory PositiveNormalizationMemoryBounds PositiveNormalizationReductionProfile
  NormalizedMemorySafety NormalizedMemorySubstitution.

Module NormalizedMemoryDescent.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction NormalizedGradeSupport.NormalizedGradeSupport
  NormalizedOperationalRanks.NormalizedOperationalRanks NormalizedRedexAllowance.NormalizedRedexAllowance
  NormalizedGreedyDescent.NormalizedGreedyDescent PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  NormalizedMemorySafety.NormalizedMemorySafety NormalizedMemorySubstitution.NormalizedMemorySubstitution.

Lemma bound_pass n (G : Ctx nat n) t d :
  TermBound G (erase t) (S d) -> TermBound G (erase (memory_pass t)) d.
Proof.
  intros [T [P HP]];destruct (steps_preserve _ _ _ (greedy_sound (erase t)) _ _ P) as [Q].
  assert (H : TermBound G (greedy (erase t)) d).
  { exists T,Q;exact (greedy_descent _ _ _ _ P _ HP _ Q). }
  now rewrite <- erase_pass in H.
Qed.

Lemma safe_keep n (G : Ctx nat n) t g d :
  Safe t G d -> Safe g G d -> Safe (Keep t g) G d.
Proof. intros HT HG;split;[exact (safe_bound _ _ _ _ HT)|split;assumption]. Qed.

Lemma safe_application n (G : Ctx nat n) f u T (P : typ G (app (erase f) (erase u)) T) d :
  Safe f G d -> Safe u G d -> isLambda (erase f)=false -> Safe (MApp f u) G d.
Proof.
  intros HF HU HL;split;[|split;assumption].
  dependent elimination P as [typ_application G ef eu A B C du U a b dc PF PU PUN PA PB PC HNC HR HE].
  pose (Q:=typ_application G (erase f) (erase u) A B C du U a b dc PF PU PUN PA PB PC HNC HR HE).
  exists C,Q;exact (application_bound _ _ _ _ _ _ _ PF PU HL
    (bound_any _ _ _ _ _ PF (safe_bound _ _ _ _ HF))
    (bound_any _ _ _ _ _ PU (safe_bound _ _ _ _ HU)) _ Q).
Qed.

Theorem apply_safe n (f : memory n) : forall (G : Ctx nat n) u T d,
  typ G (app (erase f) (erase u)) T -> Safe f G d -> Safe u G d ->
  (isLambda (erase f)=true -> forall q,TypeRank G (erase u) q -> q<=d) ->
  Safe (memory_apply f u) G d.
Proof.
  induction f;intros G u T d P HF HU HR;
    try solve [exact (safe_application _ _ _ _ _ P _ HF HU eq_refl)].
  - dependent elimination P as [typ_application G ef eu A B C du U a b dc PF PU PUN PA PB PC HNC Hread HE].
    dependent elimination PF as [typ_lambda G Ann body A B da aN bN PAnn RAnn PAN PBN HNB Pbody].
    destruct HF as [HF [N [e [ER [HA HB]]]]].
    assert (EN : N=A) by (eapply (proj1 script_unique);[exact ER|exact RAnn]);subst N.
    assert (HUrank : TypeRank G (erase u) a) by (exists A;split;constructor;assumption).
    pose proof (HR eq_refl _ HUrank) as Had.
    pose proof (safe_substitution _ _ _ _ _ _ _ _ _ PU PUN PA Hread HB HU) as HS.
    replace (Nat.max d a) with d in HS by lia.
    apply safe_keep;[apply safe_keep;[apply safe_keep;[exact HS|exact HA]|exact HU]|].
    split;[exists (𝓤 0),(typ_sort G 0 (context_of_typ PU));cbn [allowance];lia|exact I].
  - destruct HF as [HF [HF1 HF2]].
    apply safe_keep;[eapply IHf1;[exact P|exact HF1|exact HU|exact HR]|exact HF2].
Qed.

Theorem pass_safe n (t : memory n) : forall (G : Ctx nat n) d,
  Safe t G (S d) -> Safe (memory_pass t) G d.
Proof.
  induction t;intros G d HS.
  all:pose proof (bound_pass _ _ _ _ (safe_bound _ _ _ _ HS)) as HBound.
  - split;[exact HBound|exact I].
  - destruct HS as [HT [A [e [ER [HA HB]]]]];split;[exact HBound|].
    destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ ER (greedy_sound (erase t1))) as [e' [ER' EB]].
    exists A,e';rewrite erase_pass;split;[exact ER'|].
    split;[apply IHt1|apply IHt2];assumption.
  - split;[exact HBound|exact I].
  - destruct HS as [HT [A [e [ER [HA HB]]]]];split;[exact HBound|].
    destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ ER (greedy_sound (erase t1))) as [e' [ER' EB]].
    exists A,e';rewrite erase_pass;split;[exact ER'|].
    split;[apply IHt1|apply IHt2];assumption.
  - destruct HS as [[T [P HP]] [HF HU]].
    pose proof (IHt1 _ _ HF) as HF';pose proof (IHt2 _ _ HU) as HU'.
    dependent elimination P as [typ_application G ef eu A B C du U a b dc PF PU PUN PA PB PC HNC HR HE].
    destruct (steps_preserve _ _ _ (greedy_sound (erase t1)) _ _ PF) as [PF'].
    destruct (steps_preserve _ _ _ (greedy_sound (erase t2)) _ _ PU) as [PU'].
    destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ HR (greedy_sound (erase t2))) as [e [ER EB]].
    pose (P:=typ_application G (erase t1) (erase t2) A B C du U a b dc PF PU PUN PA PB PC HNC HR HE).
    assert (P' : typ G (app (erase (memory_pass t1)) (erase (memory_pass t2))) C).
    { rewrite !erase_pass;exact (typ_application G _ _ A B C e U a b dc PF' PU' PUN PA PB PC HNC ER HE). }
    eapply apply_safe;[exact P'|exact HF'|exact HU'|].
    intros HL q HQ;rewrite erase_pass in HL,HQ.
    pose proof (function_rank _ _ _ _ _ _ _ PF' PA PB) as Hrank.
    pose proof (contracted_head _ _ _ _ _ P _ HL Hrank) as Hb.
    assert (HUr : TypeRank G (greedy (erase t2)) a) by (exists A;split;constructor;assumption).
    pose proof (rank_unique _ _ _ _ _ HQ HUr) as Eq.
    unfold P in Hb;cbn [allowance] in HP,Hb;pose proof (Nat.le_max_l (S a) b);lia.
  - destruct HS as [HT [HF HU]];split;[exact HBound|].
    split;[apply IHt1|apply IHt2];assumption.
Qed.

Lemma normal_greedy n (t : Term nat n) : normalb t=true -> greedy t=t.
Proof.
  induction t;cbn [normalb greedy];intro H;try reflexivity.
  - apply andb_true_iff in H as [HA HB];now rewrite (IHt1 HA),(IHt2 HB).
  - apply andb_true_iff in H as [HA HB];now rewrite (IHt1 HA),(IHt2 HB).
  - repeat rewrite andb_true_iff in H;destruct H as [[HF HU] HL].
    rewrite (IHt1 HF),(IHt2 HU);destruct t1;try reflexivity;discriminate.
Qed.

Lemma apply_normal n (f : memory n) : forall u,
  memory_normal f=true -> memory_normal u=true -> isLambda (erase f)=false ->
  memory_normal (memory_apply f u)=true.
Proof.
  induction f;intros u HF HU HL;cbn [memory_apply memory_normal memory_head_plain erase] in *.
  - rewrite HU;reflexivity.
  - rewrite HF,HU;reflexivity.
  - rewrite HU;reflexivity.
  - discriminate.
  - rewrite HF,HU;reflexivity.
  - apply andb_true_iff in HF as [HF HG];rewrite (IHf1 u HF HU HL),HG;reflexivity.
Qed.

Theorem zero_cleanup n (t : memory n) : forall (G : Ctx nat n),
  Safe t G 0 -> memory_normal (memory_pass t)=true.
Proof.
  induction t;intros G HS;try reflexivity.
  - destruct HS as [HT [A [e [ER [HA HB]]]]];cbn [memory_pass memory_normal].
    rewrite (IHt1 _ HA),(IHt2 _ HB);reflexivity.
  - destruct HS as [HT [A [e [ER [HA HB]]]]];cbn [memory_pass memory_normal].
    rewrite (IHt1 _ HA),(IHt2 _ HB);reflexivity.
  - destruct HS as [[T [P HP]] [HF HU]].
    pose proof (zero_normal _ _ _ _ P (ltac:(lia))) as HN.
    cbn [erase normalb] in HN;repeat rewrite andb_true_iff in HN;destruct HN as [[HNF HNU] HNL].
    apply negb_true_iff in HNL;apply apply_normal;[apply (IHt1 _ HF)|apply (IHt2 _ HU)|].
    rewrite erase_pass,(normal_greedy _ _ HNF);exact HNL.
  - destruct HS as [HT [HF HU]];cbn [memory_pass memory_normal].
    rewrite (IHt1 _ HF),(IHt2 _ HU);reflexivity.
Qed.

Theorem rounds_normal n d (t : memory n) (G : Ctx nat n) :
  Safe t G d -> memory_normal (memory_rounds (S d) t)=true.
Proof.
  revert t G;induction d as [|d IH];intros t G HS;cbn [memory_rounds].
  - exact (zero_cleanup _ _ _ HS).
  - apply (IH _ G),(pass_safe _ _ _ _ HS).
Qed.

Theorem independent_profile n (G : Ctx nat n) t T (P : typ G t T) R :
  allowance P<=R -> Profile t (tower (S R) (2*nodes t+2)) (tower (S R) (2*nodes t+2)).
Proof.
  intro HP;apply original_normal_rounds_profile.
  apply (rounds_normal _ _ _ G),(safe_embed _ _ _ _ P _ HP).
Qed.

Corollary supported_profile n (G : Ctx nat n) t T (P : typ G t T) R :
  typ_supported R P -> Profile t (tower (S R) (2*nodes t+2)) (tower (S R) (2*nodes t+2)).
Proof. intro HP;apply (independent_profile _ _ _ _ P _),(supported_allowance _ _ _ _ P _ HP). Qed.

End NormalizedMemoryDescent.
Print Assumptions NormalizedMemoryDescent.apply_safe.
Print Assumptions NormalizedMemoryDescent.pass_safe.
Print Assumptions NormalizedMemoryDescent.zero_cleanup.
Print Assumptions NormalizedMemoryDescent.rounds_normal.
Print Assumptions NormalizedMemoryDescent.independent_profile.
Print Assumptions NormalizedMemoryDescent.supported_profile.
