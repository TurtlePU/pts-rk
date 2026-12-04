(** A finite redex allowance read from auxiliary typing data. Its value is
    independent of the chosen derivation. Normalized contexts avoid original
    context conversion and original type-rank uniqueness in these proofs. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedTypeJudgments
  NormalizedTypeViews NormalizedGradeSupport NormalizedOperationalRanks.

Module NormalizedRedexAllowance.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeViews.NormalizedTypeViews
  NormalizedGradeSupport.NormalizedGradeSupport NormalizedOperationalRanks.NormalizedOperationalRanks.

Fixpoint allowance {n G t T} (P : @typ n G t T) : nat :=
  match P with
  | typ_sort _ _ _|typ_variable _ _ _=>0
  | typ_product _ _ _ _ _ _ _ PA _ PB=>Nat.max (allowance PA) (allowance PB)
  | typ_lambda _ _ _ _ _ _ _ _ PA _ _ _ _ PT=>Nat.max (allowance PA) (allowance PT)
  | typ_application _ f _ _ _ _ _ _ a b _ PF PU _ _ _ _ _ _ _=>
      Nat.max (Nat.max (allowance PF) (allowance PU)) (if isLambda f then Nat.max (S a) b else 0)
  end.

Theorem allowance_unique : forall n (G : Ctx nat n) t T (P : typ G t T),
  forall U (Q : typ G t U),allowance P=allowance Q.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G->True) /\
    (forall n (G : Ctx nat n) t T (P : typ G t T),forall U (Q : typ G t U),allowance P=allowance Q)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros n G i W IW U Q;dependent elimination Q;reflexivity.
    - intros n G i W IW U Q;dependent elimination Q;reflexivity.
    - intros n G Ann B A da a b PA IHA HR PB IHB U Q.
      dependent elimination Q as [typ_product G Ann B A2 da2 a2 b2 PA2 HR2 PB2].
      assert (A=A2) by (eapply (proj1 script_unique);[exact HR|exact HR2]);subst A2.
      cbn [allowance];rewrite (IHA _ PA2),(IHB _ PB2);reflexivity.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT U Q.
      dependent elimination Q as [typ_lambda G Ann t A2 B2 da2 a2 b2 PAnn2 HR2 PA2 PB2 HNB2 PT2].
      assert (A=A2) by (eapply (proj1 script_unique);[exact HR|exact HR2]);subst A2.
      cbn [allowance];rewrite (IHAnn _ PAnn2),(IHT _ PT2);reflexivity.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR HE T Q.
      dependent elimination Q as [typ_application G f u A2 B2 C2 du2 U2 a2 b2 dc2 PF2 PU2 PUN2 PA2 PB2 PC2 HNC2 HR2 HE2].
      pose proof (type_unique _ _ _ _ _ PF PF2) as EP;injection EP as EA EB;subst A2 B2.
      pose proof (grade_unique _ _ _ _ _ PA PA2) as Ea;pose proof (grade_unique _ _ _ _ _ PB PB2) as Eb.
      subst a2 b2;cbn [allowance];rewrite (IHF _ PF2),(IHU _ PU2);reflexivity.
  }
  exact (proj2 H).
Qed.

Theorem supported_allowance : forall n (G : Ctx nat n) t T (P : typ G t T) R,
  typ_supported R P -> allowance P<=R.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G->True) /\
    (forall n (G : Ctx nat n) t T (P : typ G t T) R,typ_supported R P->allowance P<=R)).
  { apply judgment_induction;intros;cbn [allowance typ_supported] in *;try lia.
    - destruct H1 as [HG [HA HB]];specialize (H _ HA);specialize (H0 _ HB);lia.
    - destruct H3 as [HG [HA [HB [HC HD]]]];specialize (H _ HA);specialize (H2 _ HD);lia.
    - destruct H5 as [HG [HF [HU [HUN [HA [HB HC]]]]]];specialize (H _ HF);specialize (H0 _ HU).
      destruct (isLambda f);lia.
  }
  exact (proj2 H).
Qed.

Lemma function_rank n (G : Ctx nat n) f A B a b : typ G f (Π A B) ->
  typ G A (𝓤 a) -> typ (G & A) B (𝓤 b) -> TypeRank G f (Nat.max (S a) b).
Proof.
  intros PF PA PB;pose proof (type_normal _ _ _ _ PF) as HN;apply andb_true_iff in HN as [HA HB].
  exists (Π A B);split;[constructor;exact PF|constructor].
  exact (typ_product G A B A (quote A) a b PA (proj2 (quote_normal _ _ HA)) PB).
Qed.

Theorem zero_normal : forall n (G : Ctx nat n) t T (P : typ G t T),
  allowance P=0 -> normalb t=true.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G->True) /\
    (forall n (G : Ctx nat n) t T (P : typ G t T),allowance P=0->normalb t=true)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros;reflexivity.
    - intros;reflexivity.
    - intros n G Ann B A da a b PA IHA HR PB IHB E;cbn [allowance] in E.
      cbn [normalb];rewrite (IHA ltac:(lia)),(IHB ltac:(lia));reflexivity.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT E;cbn [allowance] in E.
      cbn [normalb];rewrite (IHAnn ltac:(lia)),(IHT ltac:(lia));reflexivity.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR HE E.
      cbn [allowance] in E;cbn [normalb];rewrite (IHF ltac:(lia)),(IHU ltac:(lia)).
      destruct (isLambda f);[pose proof (Nat.le_max_l (S a) b);lia|reflexivity].
  }
  exact (proj2 H).
Qed.

Theorem exposed_lambda : forall n (G : Ctx nat n) t T (P : typ G t T) r,
  TypeRank G t r -> isLambda t=false -> isLambda (greedy t)=true -> r<=allowance P.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G->True) /\
    (forall n (G : Ctx nat n) t T (P : typ G t T) r,TypeRank G t r ->
      isLambda t=false -> isLambda (greedy t)=true -> r<=allowance P)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros n G i W IW r HR HB HA;discriminate HA.
    - intros n G i W IW r HR HB HA;discriminate HA.
    - intros n G Ann B A da a b PA IHA HR PB IHB r Hrank Hbefore Hafter;discriminate Hafter.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT r Hrank Hbefore Hafter;discriminate Hbefore.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR HE r Hrank Hbefore Hafter.
      pose proof (function_rank _ _ _ _ _ _ _ PF PA PB) as HF.
      assert (HC : TypeRank G (app f u) b).
      { exists C;split;constructor;[eapply typ_application;eassumption|exact PC]. }
      pose proof (rank_unique _ _ _ _ _ Hrank HC) as Er;subst r.
      assert (HL : isLambda (greedy f)=true).
      { cbn [greedy] in Hafter;destruct (greedy f);try discriminate;reflexivity. }
      cbn [allowance];destruct (isLambda f) eqn:HF0;[lia|].
      pose proof (IHF _ HF eq_refl HL);pose proof (Nat.le_max_r (S a) b);lia.
  }
  exact (proj2 H).
Qed.

Theorem contracted_head n (G : Ctx nat n) f u T (P : typ G (app f u) T) r :
  isLambda (greedy f)=true -> TypeRank G (greedy f) r -> r<=allowance P.
Proof.
  dependent elimination P as [typ_application G f u A B C du U a b dc PF PU PUN PA PB PC HNC HR HE].
  intros HL Hrank;pose proof (function_rank _ _ _ _ _ _ _ PF PA PB) as HF.
  pose proof (rank_reduction _ _ _ _ _ HF (greedy_sound f)) as HF'.
  pose proof (rank_unique _ _ _ _ _ Hrank HF') as Er;subst r.
  cbn [allowance];destruct (isLambda f) eqn:HF0;[lia|].
  pose proof (exposed_lambda _ _ _ _ PF _ HF HF0 HL);lia.
Qed.

End NormalizedRedexAllowance.
Print Assumptions NormalizedRedexAllowance.allowance_unique.
Print Assumptions NormalizedRedexAllowance.supported_allowance.
Print Assumptions NormalizedRedexAllowance.zero_normal.
Print Assumptions NormalizedRedexAllowance.exposed_lambda.
Print Assumptions NormalizedRedexAllowance.contracted_head.
