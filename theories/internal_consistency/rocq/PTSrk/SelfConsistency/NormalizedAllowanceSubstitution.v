(** Raw substitution can introduce a new head redex only through a variable
    image. Its independent type rank bounds that redex. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalFormAlgebra
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeViews
  NormalizedTypeRenaming NormalTypeEnvironments NormalizedHereditarySubstitution
  RawTypeSubstitution NormalizedOperationalRanks NormalizedRedexAllowance
  NormalizedAllowanceRenaming.

Module NormalizedAllowanceSubstitution.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalFormAlgebra.NormalFormAlgebra
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeViews.NormalizedTypeViews NormalizedTypeRenaming.NormalizedTypeRenaming
  NormalTypeEnvironments.NormalTypeEnvironments NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  RawTypeSubstitution.RawTypeSubstitution NormalizedOperationalRanks.NormalizedOperationalRanks
  NormalizedRedexAllowance.NormalizedRedexAllowance NormalizedAllowanceRenaming.NormalizedAllowanceRenaming.

Definition ImagesSafe q R {k n} (D : Ctx nat n) (sigma : Fin k -> Term nat n) :=
  forall i,(forall T (P : typ D (sigma i) T),allowance P<=R) /\
    (isLambda (sigma i)=true -> forall r,TypeRank D (sigma i) r -> r<=q).

Lemma lifted_images q R k n (G : Ctx nat k) (D : Ctx nat n) sigma tau ds A a
  (PA : typ D A (𝓤 a)) (HA : normalb A=true) :
  RawEnvironment q G D sigma tau ds -> ImagesSafe q R D sigma ->
  ImagesSafe q R (D & A) (transpose sigma).
Proof.
  intros EE ES i;dependent elimination i as [fzero|fsucc i].
  - split;[intros T P;dependent elimination P;cbn [allowance];lia|discriminate].
  - destruct (raw_environment_typed _ _ _ _ _ _ EE i) as [T [ET [PT]]].
    destruct (ES i) as [HS HL];split.
    + intros V Q;change (allowance Q<=R).
      pose proof (allowance_weakened _ _ _ _ PT _ _ PA HA _ Q) as EW.
      exact (eq_ind_r (fun x=>x<=R) (HS _ PT) EW).
    + change (isLambda (shift (sigma i))=true -> forall r,TypeRank (D & A) (shift (sigma i)) r -> r<=q).
      unfold shift;rewrite lambda_rename;intros Hlambda r HR.
      destruct (rank_exists _ _ _ _ PT) as [s HT].
      pose proof (rank_renaming _ _ _ _ fsucc _ _ (wf_extend D A a PA HA) (fun _=>eq_refl) HT) as HT'.
      pose proof (rank_unique _ _ _ _ _ HR HT') as E;subst r;exact (HL Hlambda _ HT).
Qed.

Lemma replacement_exposed n m (t : Term nat n) (sigma : Fin n -> Term nat m) :
  isLambda t=false -> isLambda (replace sigma t)=true ->
  exists i,t=var i /\ isLambda (sigma i)=true.
Proof.
  destruct t;cbn [replace isLambda];intros H1 H2;try discriminate.
  eexists;split;[reflexivity|exact H2].
Qed.

Theorem allowance_replacement : forall n (G : Ctx nat n) t T (P : typ G t T),
  forall q m (D : Ctx nat m) sigma tau ds R,
  wf D -> RawEnvironment q G D sigma tau ds ->
  allowance P<=R -> ImagesSafe q R D sigma ->
  forall V (Q : typ D (replace sigma t) V),allowance Q<=Nat.max R q.
Proof.
  assert (H : (forall n (G : Ctx nat n),wf G->True) /\
    (forall n (G : Ctx nat n) t T (P : typ G t T),
      forall q m (D : Ctx nat m) sigma tau ds R,
      wf D -> RawEnvironment q G D sigma tau ds ->
      allowance P<=R -> ImagesSafe q R D sigma ->
      forall V (Q : typ D (replace sigma t) V),allowance Q<=Nat.max R q)).
  { apply judgment_induction.
    - exact I.
    - intros;exact I.
    - intros n G i W IW q m D sigma tau ds R WD EE HP ES V Q.
      dependent elimination Q;cbn [allowance];lia.
    - intros n G i W IW q m D sigma tau ds R WD EE HP ES V Q.
      exact (Nat.le_trans _ _ _ (proj1 (ES i) _ Q) (Nat.le_max_l R q)).
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB q m D sigma tau ds R WD EE HP ES V Q.
      dependent elimination Q as [typ_product D Ann' B' A2 da2 a2 b2 PAnn2 HR2 PB2].
      pose proof (normalized_environment _ _ _ _ _ _ EE) as EN.
      pose proof (raw_environment_reads _ _ _ _ _ _ EE) as ER.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
      destruct (body_domain _ _ _ _ _ PB) as [aN PN].
      destruct (sorted_replacement q _ _ _ _ PN HA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
      pose proof (transported_readback _ _ _ _ _ _ _ _ _ _ HR ER EA) as HRA.
      assert (E : A'=A2) by (eapply (proj1 script_unique);[exact HRA|exact HR2]);subst A2.
      pose proof (lifted_raw_environment _ _ _ _ _ _ _ _ _ _ _ EE PN HA EA PA') as EL.
      pose proof (lifted_images _ _ _ _ _ _ _ _ _ _ _ PA' HA' EE ES) as ESL.
      cbn [allowance] in HP|-*.
      pose proof (IHAnn q _ _ _ _ _ R WD EE (ltac:(lia)) ES _ PAnn2).
      pose proof (IHB q _ _ _ _ _ R (context_of_typ PB2) EL (ltac:(lia)) ESL _ PB2);lia.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT q m D sigma tau ds R WD EE HP ES V Q.
      dependent elimination Q as [typ_lambda D Ann' t' A2 B2 da2 a2 b2 PAnn2 HR2 PA2 PB2 HNB2 PT2].
      pose proof (normalized_environment _ _ _ _ _ _ EE) as EN.
      pose proof (raw_environment_reads _ _ _ _ _ _ EE) as ER.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
      destruct (sorted_replacement q _ _ _ _ PA HA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
      pose proof (transported_readback _ _ _ _ _ _ _ _ _ _ HR ER EA) as HRA.
      assert (E : A'=A2) by (eapply (proj1 script_unique);[exact HRA|exact HR2]);subst A2.
      pose proof (lifted_raw_environment _ _ _ _ _ _ _ _ _ _ _ EE PA HA EA PA') as EL.
      pose proof (lifted_images _ _ _ _ _ _ _ _ _ _ _ PA' HA' EE ES) as ESL.
      cbn [allowance] in HP|-*.
      pose proof (IHAnn q _ _ _ _ _ R WD EE (ltac:(lia)) ES _ PAnn2).
      pose proof (IHT q _ _ _ _ _ R (context_of_typ PT2) EL (ltac:(lia)) ESL _ PT2);lia.
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR HE q m D sigma tau ds R WD EE HP ES V Q.
      dependent elimination Q as [typ_application D f' u' A2 B2 C2 du2 U2 a2 b2 dc2 PF2 PU2 PUN2 PA2 PB2 PC2 HNC2 HR2 HE2].
      pose proof (function_rank _ _ _ _ _ _ _ PF PA PB) as HF.
      pose proof (rank_raw_replacement q _ _ _ _ _ _ _ _ _ WD EE HF) as HF'.
      pose proof (function_rank _ _ _ _ _ _ _ PF2 PA2 PB2) as HF2.
      pose proof (rank_unique _ _ _ _ _ HF' HF2) as E.
      cbn [allowance] in HP|-*.
      pose proof (IHF q _ _ _ _ _ R WD EE (ltac:(lia)) ES _ PF2) as HAF.
      pose proof (IHU q _ _ _ _ _ R WD EE (ltac:(lia)) ES _ PU2) as HAU.
      destruct (isLambda (replace sigma f)) eqn:HL;[|lia].
      destruct (isLambda f) eqn:HL0;[lia|].
      destruct (replacement_exposed _ _ _ _ HL0 HL) as [i [Ei Hi]];subst f.
      pose proof (proj2 (ES i) Hi _ HF2);lia.
  }
  exact (proj2 H).
Qed.

Lemma single_images q R n (D : Ctx nat n) u T a (PU : typ D u T) :
  allowance PU<=R -> TypeRank D u a -> a<=q ->
  ImagesSafe q R D (@push nat 0 n u).
Proof.
  intros HP HR Ha i;dependent elimination i as [fzero|fsucc i].
  - split.
    + intros V Q;exact (eq_ind _ (fun x=>x<=R) HP _ (allowance_unique _ _ _ _ PU _ Q)).
    + intros HL r HQ;pose proof (rank_unique _ _ _ _ _ HR HQ);lia.
  - split;[intros V Q;dependent elimination Q;cbn [allowance];lia|discriminate].
Qed.

End NormalizedAllowanceSubstitution.
Print Assumptions NormalizedAllowanceSubstitution.lifted_images.
Print Assumptions NormalizedAllowanceSubstitution.allowance_replacement.
Print Assumptions NormalizedAllowanceSubstitution.single_images.
