(** Quantitative greedy descent proved in the independent normal-type
    judgments. No original type stability or original rank safety is used. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeReduction
  RawTypeSubstitution ReadbackTransport NormalizedOperationalRanks
  NormalizedRedexAllowance NormalizedAllowanceSubstitution.

Module NormalizedGreedyDescent.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction RawTypeSubstitution.RawTypeSubstitution
  NormalizedOperationalRanks.NormalizedOperationalRanks
  NormalizedRedexAllowance.NormalizedRedexAllowance
  NormalizedAllowanceSubstitution.NormalizedAllowanceSubstitution.

Lemma beta_bound n (G : Ctx nat n) Ann body u A B U du a d
  (PF : typ G (lam Ann body) (Π A B)) (PU : typ G u A)
  (PUN : typ G U A) (PA : typ G A (𝓤 a)) :
  readN u du=Some U -> allowance PF<=d -> allowance PU<=d -> a<=d ->
  forall T (Q : typ G (subst body u) T),allowance Q<=d.
Proof.
  dependent elimination PF as [typ_lambda G Ann body A B da aN bN PAnn RAnn PAN PBN HNB Pbody].
  intros HR HF HU Ha T Q;cbn [allowance] in HF.
  pose proof (single_raw_environment a _ _ _ _ _ _ _ PA (type_normal _ _ _ _ PU)
    PU PUN HR (Nat.le_refl a)) as EE.
  assert (HUrank : TypeRank G u a) by (exists A;split;constructor;assumption).
  pose proof (single_images a d _ _ _ _ _ PU HU HUrank (Nat.le_refl a)) as ES.
  pose proof (allowance_replacement _ _ _ _ Pbody a _ _ _ _ _ d
    (context_of_typ PU) EE (ltac:(lia)) ES _ Q) as HQ.
  exact (Nat.le_trans _ _ _ HQ (Nat.max_lub _ _ _ (Nat.le_refl d) Ha)).
Qed.

Lemma application_bound n (G : Ctx nat n) f u A B d
  (PF : typ G f (Π A B)) (PU : typ G u A) :
  isLambda f=false -> allowance PF<=d -> allowance PU<=d ->
  forall T (Q : typ G (app f u) T),allowance Q<=d.
Proof.
  intros HF HAF HAU T Q.
  dependent elimination Q as [typ_application G f u A2 B2 C2 du2 U2 a2 b2 dc2 PF2 PU2 PUN2 PA2 PB2 PC2 HNC2 HR2 HE2].
  pose proof (allowance_unique _ _ _ _ PF _ PF2).
  pose proof (allowance_unique _ _ _ _ PU _ PU2).
  cbn [allowance];rewrite HF;lia.
Qed.

Lemma contract_bound n (G : Ctx nat n) f u A B U du a d
  (PF : typ G f (Π A B)) (PU : typ G u A)
  (PUN : typ G U A) (PA : typ G A (𝓤 a)) :
  readN u du=Some U -> allowance PF<=d -> allowance PU<=d ->
  (isLambda f=true -> a<=d) ->
  forall T (Q : typ G (match f with lam _ body=>subst body u|_=>app f u end) T),allowance Q<=d.
Proof.
  intros HR HF HU Ha;destruct f;
    try solve [exact (application_bound _ _ _ _ _ _ _ PF PU eq_refl HF HU)].
  exact (beta_bound _ _ _ _ _ _ _ _ _ _ _ PF PU PUN PA HR HF HU (Ha eq_refl)).
Qed.

Theorem greedy_descent : forall n (G : Ctx nat n) t T (P : typ G t T) d,
  allowance P<=S d -> forall V (Q : typ G (greedy t) V),allowance Q<=d.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G->True) /\
    (forall n (G : Ctx nat n) t T (P : typ G t T) d,
      allowance P<=S d -> forall V (Q : typ G (greedy t) V),allowance Q<=d)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros n G i W IW d HP V Q;dependent elimination Q;cbn [allowance];lia.
    - intros n G i W IW d HP V Q;dependent elimination Q;cbn [allowance];lia.
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB d HP V Q.
      dependent elimination Q as [typ_product G Ann' B' A2 da2 a2 b2 PAnn2 HR2 PB2].
      destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ HR (greedy_sound Ann)) as [e [ER EB]].
      assert (E : A=A2) by (eapply (proj1 script_unique);[exact ER|exact HR2]);subst A2.
      cbn [allowance] in HP|-*.
      pose proof (IHAnn d (ltac:(lia)) _ PAnn2);pose proof (IHB d (ltac:(lia)) _ PB2);lia.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT d HP V Q.
      dependent elimination Q as [typ_lambda G Ann' t' A2 B2 da2 a2 b2 PAnn2 HR2 PA2 PB2 HNB2 PT2].
      destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ HR (greedy_sound Ann)) as [e [ER EB]].
      assert (E : A=A2) by (eapply (proj1 script_unique);[exact ER|exact HR2]);subst A2.
      cbn [allowance] in HP|-*.
      pose proof (IHAnn d (ltac:(lia)) _ PAnn2);pose proof (IHT d (ltac:(lia)) _ PT2);lia.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR HE d HP V Q.
      destruct (steps_preserve _ _ _ (greedy_sound f) _ _ PF) as [PF'].
      destruct (steps_preserve _ _ _ (greedy_sound u) _ _ PU) as [PU'].
      destruct (ReadbackTransport.ReadbackTransport.forward _ _ _ _ _ HR (greedy_sound u)) as [e [ER EB]].
      pose (P := typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC HR HE).
      cbn [allowance] in HP.
      assert (HAF : allowance PF'<=d) by (apply IHF;lia).
      assert (HAU : allowance PU'<=d) by (apply IHU;lia).
      assert (Ha : isLambda (greedy f)=true -> a<=d).
      { intro HL;pose proof (function_rank _ _ _ _ _ _ _ PF' PA PB) as Hrank.
        pose proof (contracted_head _ _ _ _ _ P _ HL Hrank) as Hb.
        unfold P in Hb;cbn [allowance] in Hb;pose proof (Nat.le_max_l (S a) b);lia. }
      exact (contract_bound _ _ _ _ _ _ _ _ _ _ PF' PU' PUN PA ER HAF HAU Ha _ Q).
  }
  exact (proj2 H).
Qed.

Theorem rounds_normal n (G : Ctx nat n) t T (P : typ G t T) d :
  allowance P<=d -> normalb (rounds d t)=true.
Proof.
  revert t T P;induction d as [|d IH];intros t T P HP;cbn [rounds].
  - apply (zero_normal _ _ _ _ P);lia.
  - destruct (steps_preserve _ _ _ (greedy_sound t) _ _ P) as [Q].
    apply (IH _ _ Q);exact (greedy_descent _ _ _ _ P _ HP _ Q).
Qed.

End NormalizedGreedyDescent.
Print Assumptions NormalizedGreedyDescent.beta_bound.
Print Assumptions NormalizedGreedyDescent.contract_bound.
Print Assumptions NormalizedGreedyDescent.greedy_descent.
Print Assumptions NormalizedGreedyDescent.rounds_normal.
