(** Complete field bounds for substitution by normal non-lambda images.
    Image subjects and image proof metadata have separate budgets; entering
    a binder does not multiply the newly accumulated context-field budget.
    Substitution which introduces lambdas remains a separate obligation. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback PositiveNormalizationReadbackWorkers
  NormalizationReadbackScripts NormalFormAlgebra NormalTypeEnvironments
  NormalTypeSubstitutionReadback NormalizedTypeJudgments NormalizedTypeStructure NormalizedHereditarySubstitution
  NormalizedTypeRenaming NormalizedTypeClassifier NormalizedTypingMemory NormalizedTypingMemoryUnique
  NormalizedClassifierFields NormalizedFieldStructure NormalizedMemoryMetadata.
Module NormalizedNeutralSubstitution.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalFormAlgebra.NormalFormAlgebra NormalTypeEnvironments.NormalTypeEnvironments
  NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalizedTypeRenaming.NormalizedTypeRenaming NormalizedTypeClassifier.NormalizedTypeClassifier
  NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedTypingMemoryUnique.NormalizedTypingMemoryUnique
  NormalizedClassifierFields.NormalizedClassifierFields NormalizedFieldStructure.NormalizedFieldStructure
  NormalizedMemoryMetadata.NormalizedMemoryMetadata.

Definition neutral_images {k n} (sigma:Fin k->Term nat n):=
  forall i,normalb (sigma i)=true /\ isLambda (sigma i)=false.
Lemma lifted_neutral k n (sigma:Fin k->Term nat n) : neutral_images sigma ->
  neutral_images (transpose sigma).
Proof.
  intros H i;dependent elimination i;cbn [transpose fin_match];[split;reflexivity|].
  unfold shift;rewrite lambda_rename;split;[apply normal_rename|];apply H.
Qed.
Lemma replaced_head k n (sigma:Fin k->Term nat n) (t:Term nat k) :
  neutral_images sigma -> isLambda (replace sigma t)=isLambda t.
Proof. intro H;destruct t;cbn [replace isLambda];try reflexivity;apply H. Qed.
Lemma replaced_form r k (t:Term nat k) : normalb t=true ->
  forall n (sigma:Fin k->Term nat n),neutral_images sigma ->
  replace_nf r t sigma=Some (replace sigma t).
Proof.
  unfold replace_nf;induction t;intros HN m sigma HS;cbn [replace_form replace];try reflexivity.
  - apply andb_true_iff in HN as [HA HB];rewrite (IHt1 HA _ _ HS),(IHt2 HB _ _ (lifted_neutral _ _ _ HS));reflexivity.
  - apply andb_true_iff in HN as [HA HB];rewrite (IHt1 HA _ _ HS),(IHt2 HB _ _ (lifted_neutral _ _ _ HS));reflexivity.
  - change (normalb t1 && normalb t2 && negb (isLambda t1)=true) in HN.
    repeat rewrite andb_true_iff in HN;destruct HN as [[HF HU] HL].
    rewrite (IHt1 HF _ _ HS),(IHt2 HU _ _ HS);apply apply_neutral.
    rewrite replaced_head by exact HS;apply negb_true_iff,HL.
Qed.
Lemma replaced_normal k n (sigma:Fin k->Term nat n) (t:Term nat k) :
  neutral_images sigma -> normalb t=true -> normalb (replace sigma t)=true.
Proof.
  intros HS HT;eapply (replacement_normal 0);[exact HT|intro i;apply HS|apply replaced_form;assumption].
Qed.
Lemma replaced_read k n (sigma:Fin k->Term nat n) t T d :
  neutral_images sigma -> readN t d=Some T ->
  readN (replace sigma t) (replaced_script 0 d t sigma)=Some (replace sigma T).
Proof.
  intros HS HR;eapply replaced_readback;[exact HR|intro i;apply HS|].
  apply replaced_form;[exact (proj1 (proj1 readback_formed _ _ _ _ HR))|exact HS].
Qed.
Lemma lifted_nodes k n (sigma:Fin k->Term nat n) K : 1<=K ->
  (forall i,nodes (sigma i)<=K) -> forall i,nodes (transpose sigma i)<=K.
Proof.
  intros HK HS i;dependent elimination i;cbn [transpose fin_match nodes];[exact HK|].
  unfold shift;rewrite nodes_rename;apply HS.
Qed.
Lemma shifted_replacement k n (sigma:Fin k->Term nat n) (t:Term nat k) :
  replace (transpose sigma) (shift t)=shift (replace sigma t).
Proof. unfold shift;rewrite replace_rename,rename_replace;reflexivity. Qed.

Definition images_bounded {k n} (G:Ctx nat k) (D:Ctx nat n) sigma K:=
  forall i,exists Q:typ D (sigma i) (replace sigma (G!!i)),typing_fields Q<=K.
Lemma lifted_images_bounded k n (G:Ctx nat k) (D:Ctx nat n) sigma A a
  (PA:typ D (replace sigma A) (𝓤 a)) (HA:normalb (replace sigma A)=true) K :
  images_bounded G D sigma K -> typing_fields PA<=K ->
  images_bounded (G&A) (D&replace sigma A) (transpose sigma) K.
Proof.
  intros HI HP i;dependent elimination i as [fzero|fsucc i];cbn [index];rewrite shifted_replacement.
  - exists (typ_variable (D&replace sigma A) fzero (wf_extend _ _ _ PA HA)).
    pose proof (subject_fields _ _ _ _ PA);pose proof (nodes_positive (replace sigma A)).
    change (Nat.max 1 (Nat.max (nodes (shift (replace sigma A))) (typing_fields PA))<=K).
    unfold shift;rewrite nodes_rename;lia.
  - destruct (HI i) as [Q HQ].
    exists (weakened _ _ _ _ Q _ _ PA HA);apply weakened_fields;assumption.
Qed.
Lemma replaced_field k n (t:Term nat k) (sigma:Fin k->Term nat n) K B M :
  1<=K -> (forall i,nodes (sigma i)<=K) -> nodes t<=M -> M*K<=B ->
  nodes (replace sigma t)<=B.
Proof.
  intros HK HS HT HB;eapply Nat.le_trans;[exact (nodes_replace t n sigma K HK HS)|].
  eapply Nat.le_trans;[apply Nat.mul_le_mono_r,HT|exact HB].
Qed.

Theorem bounded_exists fuel : forall k (G:Ctx nat k) t T (P:typ G t T),
  typ_size P<fuel -> forall n (D:Ctx nat n) sigma (WD:wf D) K B,
  neutral_images sigma -> 1<=K -> (forall i,nodes (sigma i)<=K) ->
  typing_fields P*K<=B -> context_fields WD<=B -> images_bounded G D sigma B ->
  exists Q:typ D (replace sigma t) (replace sigma T),typing_fields Q<=B.
Proof.
  induction fuel as [|fuel IH];intros k G t T P Hsize n D sigma WD K Bound HS HK HN HP HW HI;[lia|].
  pose proof (replaced_field _ _ t sigma K Bound (typing_fields P) HK HN
    (subject_fields _ _ _ _ P) HP) as HT.
  pose proof (replaced_field _ _ T sigma K Bound (typing_fields P) HK HN
    (type_fields _ _ _ _ P) HP) as HU.
  destruct P as [k G i W|k G i W|
    k G Ann B A da a b PAnn HR PB|
    k G Ann t A B da a b PAnn HR PA PB HNB Pt|
    k G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR EC];
    cbn [typ_size] in Hsize;cbn [typing_fields] in HP;cbn [replace] in HT,HU|-*.
  - exists (typ_sort D i WD);cbn [typing_fields];repeat apply Nat.max_lub;assumption.
  - exact (HI i).
  - pose proof (body_domain_smaller _ _ _ _ _ PB) as HSize;
      pose proof (domain_fields _ _ _ _ _ PB) as HFields.
    destruct (body_domain _ _ _ _ _ PB) as [aN PN] eqn:EN.
    change (typ_size PN<typ_size PB) in HSize.
    change (typing_fields PN<=typing_fields PB) in HFields.
    destruct (IH _ _ _ _ PN ltac:(lia) _ _ sigma WD K Bound HS HK HN ltac:(nia) HW HI) as [PN' HPN].
    assert (HA:normalb (replace sigma A)=true)
      by (apply replaced_normal;[exact HS|exact (proj1 (proj1 readback_formed _ _ _ _ HR))]).
    pose (WN:=wf_extend D (replace sigma A) aN PN' HA).
    assert (HWN:context_fields WN<=Bound) by exact HPN.
    pose proof (lifted_images_bounded _ _ G D sigma A aN PN' HA Bound HI HPN) as HIL.
    destruct (IH _ _ _ _ PAnn ltac:(lia) _ _ sigma WD K Bound HS HK HN ltac:(nia) HW HI) as [PAnn' HAnn].
    destruct (IH _ _ _ _ PB ltac:(lia) _ _ (transpose sigma) WN K Bound
      (lifted_neutral _ _ _ HS) HK (lifted_nodes _ _ _ _ HK HN) ltac:(nia) HWN HIL) as [PB' HB].
    pose proof (replaced_read _ _ sigma _ _ _ HS HR) as ER.
    exists (typ_product D (replace sigma Ann) (replace (transpose sigma) B)
      (replace sigma A) (replaced_script 0 da Ann sigma) a b PAnn' ER PB').
    pose proof (subject_fields _ _ _ _ PN');cbn [typing_fields];repeat apply Nat.max_lub;try assumption;lia.
  - destruct (IH _ _ _ _ PA ltac:(lia) _ _ sigma WD K Bound HS HK HN ltac:(nia) HW HI) as [PA' HAfields].
    assert (HA:normalb (replace sigma A)=true)
      by (apply replaced_normal;[exact HS|exact (proj1 (proj1 readback_formed _ _ _ _ HR))]).
    pose (WN:=wf_extend D (replace sigma A) a PA' HA).
    assert (HWN:context_fields WN<=Bound) by exact HAfields.
    pose proof (lifted_images_bounded _ _ G D sigma A a PA' HA Bound HI HAfields) as HIL.
    destruct (IH _ _ _ _ PAnn ltac:(lia) _ _ sigma WD K Bound HS HK HN ltac:(nia) HW HI) as [PAnn' HAnn].
    destruct (IH _ _ _ _ PB ltac:(lia) _ _ (transpose sigma) WN K Bound
      (lifted_neutral _ _ _ HS) HK (lifted_nodes _ _ _ _ HK HN) ltac:(nia) HWN HIL) as [PB' HB].
    destruct (IH _ _ _ _ Pt ltac:(lia) _ _ (transpose sigma) WN K Bound
      (lifted_neutral _ _ _ HS) HK (lifted_nodes _ _ _ _ HK HN) ltac:(nia) HWN HIL) as [Pt' Ht].
    pose proof (replaced_read _ _ sigma _ _ _ HS HR) as ER.
    exists (typ_lambda D (replace sigma Ann) (replace (transpose sigma) t)
      (replace sigma A) (replace (transpose sigma) B) (replaced_script 0 da Ann sigma) a b
      PAnn' ER PA' PB' (replaced_normal _ _ _ _ (lifted_neutral _ _ _ HS) HNB) Pt').
    cbn [typing_fields];repeat apply Nat.max_lub;assumption.
  - destruct (IH _ _ _ _ PA ltac:(lia) _ _ sigma WD K Bound HS HK HN ltac:(nia) HW HI) as [PA' HAfields].
    assert (HA:normalb (replace sigma A)=true)
      by (apply replaced_normal;[exact HS|exact (type_normal _ _ _ _ Pu)]).
    pose (WN:=wf_extend D (replace sigma A) a PA' HA).
    assert (HWN:context_fields WN<=Bound) by exact HAfields.
    pose proof (lifted_images_bounded _ _ G D sigma A a PA' HA Bound HI HAfields) as HIL.
    destruct (IH _ _ _ _ Pf ltac:(lia) _ _ sigma WD K Bound HS HK HN ltac:(nia) HW HI) as [Pf' Hf].
    destruct (IH _ _ _ _ Pu ltac:(lia) _ _ sigma WD K Bound HS HK HN ltac:(nia) HW HI) as [Pu' Hu].
    destruct (IH _ _ _ _ PUN ltac:(lia) _ _ sigma WD K Bound HS HK HN ltac:(nia) HW HI) as [PUN' HUN].
    destruct (IH _ _ _ _ PB ltac:(lia) _ _ (transpose sigma) WN K Bound
      (lifted_neutral _ _ _ HS) HK (lifted_nodes _ _ _ _ HK HN) ltac:(nia) HWN HIL) as [PB' HB].
    destruct (IH _ _ _ _ PC ltac:(lia) _ _ sigma WD K Bound HS HK HN ltac:(nia) HW HI) as [PC' HC].
    pose proof (replaced_read _ _ sigma _ _ _ HS HR) as ER.
    pose proof (replaced_read _ _ sigma _ _ _ HS EC) as EE;rewrite replace_subst in EE.
    exists (typ_application D (replace sigma f) (replace sigma u) (replace sigma A)
      (replace (transpose sigma) B) (replace sigma C) (replaced_script 0 du u sigma)
      (replace sigma U) a b (replaced_script 0 dc (subst B U) sigma)
      Pf' Pu' PUN' PA' PB' PC' (replaced_normal _ _ _ _ HS HNC) ER EE).
    cbn [typing_fields];repeat apply Nat.max_lub;assumption.
Qed.

Theorem actual_fields k (G:Ctx nat k) t T (P:typ G t T) n (D:Ctx nat n)
  sigma (WD:wf D) K B :
  neutral_images sigma -> 1<=K -> (forall i,nodes (sigma i)<=K) ->
  typing_fields P*K<=B -> context_fields WD<=B -> images_bounded G D sigma B ->
  forall Q:typ D (replace sigma t) (replace sigma T),typing_fields Q<=B.
Proof.
  intros HS HK HN HP HW HI Q.
  destruct (bounded_exists (S (typ_size P)) _ _ _ _ P (Nat.lt_succ_diag_r _) _ _ _ WD K B
    HS HK HN HP HW HI) as [Q' HQ].
  rewrite (typing_fields_unique _ _ _ _ Q Q');exact HQ.
Qed.

Lemma variable_fields n (G:Ctx nat n) (W:wf G) i :
  typing_fields (typ_variable G i W)<=context_fields W.
Proof.
  destruct (lookup_classifier _ _ W i) as [a P].
  pose proof (lookup_fields _ _ W i a P);pose proof (subject_fields _ _ _ _ P);
    pose proof (nodes_positive (G!!i));cbn [typing_fields nodes];lia.
Qed.
Lemma single_shift n (t u:Term nat n) : subst (shift t) u=t.
Proof. unfold subst,shift;rewrite replace_rename;apply replace_var. Qed.
Lemma single_neutral n (u:Term nat n) : normalb u=true -> isLambda u=false ->
  neutral_images (@push nat 0 n u).
Proof. intros HN HL i;dependent elimination i;cbn [push fin_match normalb isLambda];auto. Qed.
Lemma single_images n (D:Ctx nat n) A u (Pu:typ D u A) (WD:wf D) B :
  typing_fields Pu<=B -> context_fields WD<=B ->
  images_bounded (D&A) D (@push nat 0 n u) B.
Proof.
  intros HP HW i;dependent elimination i as [fzero|fsucc i].
  - change (exists Q:typ D u (subst (shift A) u),typing_fields Q<=B).
    rewrite single_shift;exists Pu;exact HP.
  - change (exists Q:typ D (var i) (subst (shift (D!!i)) u),typing_fields Q<=B).
    rewrite single_shift;exists (typ_variable D i WD).
    eapply Nat.le_trans;[apply variable_fields|exact HW].
Qed.

Corollary single_actual n (D:Ctx nat n) A u t T (P:typ (D&A) t T) (Pu:typ D u A) :
  normalb u=true -> isLambda u=false ->
  forall Q:typ D (subst t u) (subst T u),
    typing_fields Q<=Nat.max (typing_fields P*nodes u) (typing_fields Pu).
Proof.
  intros HN HL Q;set (B:=Nat.max (typing_fields P*nodes u) (typing_fields Pu)).
  pose (WD:=context_of_typ Pu).
  assert (HW:context_fields WD<=B).
  { eapply Nat.le_trans;[exact (context_bound _ _ _ _ Pu WD)|unfold B;apply Nat.le_max_r]. }
  apply (actual_fields _ _ _ _ P _ D (@push nat 0 n u) WD (nodes u) B).
  - apply single_neutral;assumption.
  - apply nodes_positive.
  - intro i;dependent elimination i;cbn [push fin_match nodes];[lia|apply nodes_positive].
  - unfold B;apply Nat.le_max_l.
  - exact HW.
  - apply (single_images _ _ _ _ Pu WD B);[unfold B;apply Nat.le_max_r|exact HW].
Qed.

Corollary hereditary_single_actual r n (D:Ctx nat n) A u t T
  (P:typ (D&A) t T) (Pu:typ D u A) v V :
  normalb u=true -> isLambda u=false -> normalb t=true ->
  subst_nf r 0 n t u=Some v -> subst_nf r 0 n T u=Some V ->
  forall Q:typ D v V,typing_fields Q<=Nat.max (typing_fields P*nodes u) (typing_fields Pu).
Proof.
  intros HN HL HT Et ET Q;rewrite !subst_nf_replace in Et,ET.
  pose proof (replaced_form r (S n) t HT n (@push nat 0 n u) (single_neutral n u HN HL)) as Et'.
  pose proof (replaced_form r (S n) T (type_normal _ _ _ _ P) n (@push nat 0 n u) (single_neutral n u HN HL)) as ET'.
  change (@replace_nf r (S n) n t (@push nat 0 n u)=Some v) in Et.
  change (@replace_nf r (S n) n T (@push nat 0 n u)=Some V) in ET.
  rewrite Et' in Et;rewrite ET' in ET.
  assert (v=subst t u) by (injection Et as E;symmetry;exact E).
  assert (V=subst T u) by (injection ET as E;symmetry;exact E).
  subst v V;apply single_actual;assumption.
Qed.

Theorem beta_actual n (G:Ctx nat n) Ann body u C (P:typ G (app (lam Ann body) u) C) :
  normalb u=true -> isLambda u=false ->
  forall Q:typ G (subst body u) C,typing_fields Q<=typing_fields P*nodes u.
Proof.
  intros HN HL;remember (typing_fields P) as M eqn:EM.
  dependent elimination P as [typ_application G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR EC].
  assert (HF:typing_fields Pf<=M) by (rewrite EM;cbn [typing_fields];lia).
  assert (HU:typing_fields Pu<=M) by (rewrite EM;cbn [typing_fields];lia).
  assert (EU:u=U) by (eapply normal_read_identity;[exact HN|exact HR]);subst U.
  dependent elimination Pf as [typ_lambda G Ann body A B da a' b' PAnn ER PAA PBB HNB Pt].
  assert (HT:typing_fields Pt<=M) by (cbn [typing_fields] in HF;lia).
  assert (HCB:normalb (subst B u)=true).
  { apply (replaced_normal _ _ (@push nat 0 _ u) B);[apply single_neutral;assumption|exact HNB]. }
  assert (EC':subst B u=C) by (eapply normal_read_identity;[exact HCB|exact EC]);subst C.
  intro Q;pose proof (single_actual _ _ _ _ _ _ Pt Pu HN HL Q) as HQ.
  pose proof (nodes_positive u);apply Nat.le_trans with (m:=Nat.max (typing_fields Pt*nodes u) (typing_fields Pu));[exact HQ|].
  apply Nat.max_lub;[apply Nat.mul_le_mono_r,HT|nia].
Qed.
End NormalizedNeutralSubstitution.
Print Assumptions NormalizedNeutralSubstitution.replaced_form.
Print Assumptions NormalizedNeutralSubstitution.replaced_read.
Print Assumptions NormalizedNeutralSubstitution.lifted_images_bounded.
Print Assumptions NormalizedNeutralSubstitution.bounded_exists.
Print Assumptions NormalizedNeutralSubstitution.actual_fields.
Print Assumptions NormalizedNeutralSubstitution.single_actual.
Print Assumptions NormalizedNeutralSubstitution.hereditary_single_actual.
Print Assumptions NormalizedNeutralSubstitution.beta_actual.
