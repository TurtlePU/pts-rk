(** Hereditary substitution for normal-form subjects in the auxiliary
    typing data. Rank descent is justified by the OLD function classifier;
    no type stability, confluence or original normalization theorem is used.
    Raw typing preservation and original-source coverage are separate. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Arith.Wf_nat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback PositiveNormalizationReadbackWorkers
  NormalizationReadbackScripts NormalFormAlgebra NormalTypeSubstitutionReadback
  NormalizedTypeJudgments NormalizedTypeViews NormalTypeEnvironments.

Module NormalizedHereditarySubstitution.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalFormAlgebra.NormalFormAlgebra
  NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeViews.NormalizedTypeViews
  NormalTypeEnvironments.NormalTypeEnvironments.

Lemma normal_read_identity n (t u : Term nat n) d :
  normalb t=true -> readN t d=Some u -> t=u.
Proof.
  intros HT E; eapply (proj1 script_unique); [exact (proj2 (quote_normal _ _ HT))|exact E].
Qed.

Lemma product_grade_bound r n (G : Ctx nat n) A B a b :
  Classified r G (Π A B) -> normalb A=true ->
  typ G A (𝓤 a) -> typ (G & A) B (𝓤 b) -> S a<=r /\ b<=r.
Proof.
  intros [s [HS [HP]]] HA PA PB.
  destruct (product_parts _ _ _ _ _ HP HA) as [a' b' PA' PB' ES].
  pose proof (grade_unique _ _ _ _ _ PA PA') as EA.
  pose proof (grade_unique _ _ _ _ _ PB PB') as EB.
  pose proof (Nat.le_max_l (S a') b'); pose proof (Nat.le_max_r (S a') b'); lia.
Qed.

Lemma normal_lambda_body n (D : Ctx nat n) Ann body A B :
  typ D (lam Ann body) (Π A B) -> normalb Ann=true ->
  Ann=A /\ inhabited (typ (D & A) body B).
Proof.
  intros P HN; dependent elimination P as [typ_lambda D Ann body A B da a b
    PAnn HR PA PB HNB Pt].
  pose proof (normal_read_identity _ _ _ _ HN HR) as EA.
  subst; split; [reflexivity|constructor; assumption].
Qed.

Definition SubstitutionSpec r {n} (G : Ctx nat n) t T : Prop :=
  normalb t=true -> forall m (D : Ctx nat m) (sigma : Fin n -> Term nat m),
  wf D -> Environment r G D sigma ->
  exists v V, replace_nf r t sigma=Some v /\ replace_nf r T sigma=Some V /\
    inhabited (typ D v V) /\
    (isLambda t=false -> isLambda v=true -> Classified r G T).

Definition Hereditary r : Prop := forall n (G : Ctx nat n) t T,
  typ G t T -> SubstitutionSpec r G t T.

Theorem hereditary_step r :
  (forall s,s<r -> Hereditary s) -> Hereditary r.
Proof.
  intro Lower.
  assert (H : (forall n (G : Ctx nat n), wf G -> True) /\
    (forall n (G : Ctx nat n) t T, typ G t T -> SubstitutionSpec r G t T)).
  { apply judgment_induction.
    - exact I.
    - intros; exact I.
    - intros n G i W IW HN m D sigma WD HE.
      exists (𝓤 i),(𝓤 0); split; [reflexivity|]; split; [reflexivity|]; split.
      + constructor; exact (typ_sort D i WD).
      + discriminate.
    - intros n G i W IW HN m D sigma WD HE.
      destruct (environment_typed _ _ _ _ HE i) as [T [ET PT]].
      exists (sigma i),T; split; [reflexivity|]; split; [exact ET|]; split; [exact PT|].
      intros _ HL; exact (environment_lambda _ _ _ _ HE i HL).
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB HN m D sigma WD HE.
      apply andb_true_iff in HN as [HAnn HB].
      pose proof (normal_read_identity _ _ _ _ HAnn HR) as EA; subst A.
      destruct (IHAnn HAnn m D sigma WD HE) as [A' [V [EA [EV [[PA'] HAhead]]]]].
      change (Some (𝓤 a)=Some V) in EV; injection EV as EV; subst V.
      pose proof (replacement_normal _ _ _ _ _ _ HAnn (environment_normal _ _ _ _ HE) EA) as HA'.
      pose proof (lifted_environment _ _ _ _ _ _ _ _ _ HE PAnn HAnn EA PA') as EL.
      pose (WL := wf_extend D A' a PA' HA').
      destruct (IHB HB _ _ _ WL EL) as [B' [V [EB [EV [[PB'] HBhead]]]]].
      change (Some (𝓤 b)=Some V) in EV; injection EV as EV; subst V.
      exists (Π A' B'),(𝓤 (Nat.max (S a) b)); split.
      + change (match replace_nf r Ann sigma,replace_nf r B (transpose sigma) with
          Some x,Some y=>Some (Π x y)|_,_=>None end=Some (Π A' B')).
        now rewrite EA,EB.
      + split; [reflexivity|]; split.
        * constructor; exact (typ_product D A' B' A' (quote A') a b PA'
            (proj2 (quote_normal _ _ HA')) PB').
        * discriminate.
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT
        HN m D sigma WD HE.
      apply andb_true_iff in HN as [HAnn Ht].
      pose proof (normal_read_identity _ _ _ _ HAnn HR) as EA; subst A.
      destruct (IHA HAnn m D sigma WD HE) as [A' [V [EA [EV [[PA'] HAhead]]]]].
      change (Some (𝓤 a)=Some V) in EV; injection EV as EV; subst V.
      pose proof (replacement_normal _ _ _ _ _ _ HAnn (environment_normal _ _ _ _ HE) EA) as HA'.
      pose proof (lifted_environment _ _ _ _ _ _ _ _ _ HE PA HAnn EA PA') as EL.
      pose (WL := wf_extend D A' a PA' HA').
      destruct (IHB HNB _ _ _ WL EL) as [B' [V [EB [EV [[PB'] HBhead]]]]].
      change (Some (𝓤 b)=Some V) in EV; injection EV as EV; subst V.
      destruct (IHT Ht _ _ _ WL EL) as [t' [V [Et [EV [[Pt'] Hthead]]]]].
      rewrite EB in EV; injection EV as EV; subst V.
      pose proof (replacement_normal _ _ _ _ _ _ HNB (environment_normal _ _ _ _ EL) EB) as HB'.
      exists (lam A' t'),(Π A' B'); split.
      + change (match replace_nf r Ann sigma,replace_nf r t (transpose sigma) with
          Some x,Some y=>Some (lam x y)|_,_=>None end=Some (lam A' t')).
        now rewrite EA,Et.
      + split.
        * change (match replace_nf r Ann sigma,replace_nf r B (transpose sigma) with
            Some x,Some y=>Some (Π x y)|_,_=>None end=Some (Π A' B')).
          now rewrite EA,EB.
        * split; [|discriminate].
          constructor; exact (typ_lambda D A' t' A' B' (quote A') a b PA'
            (proj2 (quote_normal _ _ HA')) PA' PB' HB' Pt').
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC
        HN m D sigma WD HE.
      change (normalb f && normalb u && negb (isLambda f)=true) in HN.
      repeat rewrite andb_true_iff in HN; destruct HN as [[Hf Hu] Hnf]; apply negb_true_iff in Hnf.
      pose proof (normal_read_identity _ _ _ _ Hu HR) as EU; subst U.
      pose proof (type_normal _ _ _ _ PU) as HA.
      pose proof (type_normal _ _ _ _ PF) as HP; apply andb_true_iff in HP as [_ HB].
      destruct (IHA HA m D sigma WD HE) as [A' [V [EA [EV [[PA'] HAhead]]]]].
      change (Some (𝓤 a)=Some V) in EV; injection EV as EV; subst V.
      pose proof (replacement_normal _ _ _ _ _ _ HA (environment_normal _ _ _ _ HE) EA) as HA'.
      pose proof (lifted_environment _ _ _ _ _ _ _ _ _ HE PA HA EA PA') as EL.
      pose (WL := wf_extend D A' a PA' HA').
      destruct (IHB HB _ _ _ WL EL) as [B' [V [EB [EV [[PB'] HBhead]]]]].
      change (Some (𝓤 b)=Some V) in EV; injection EV as EV; subst V.
      destruct (IHF Hf m D sigma WD HE) as [F [V [EF [EV [[PF'] HFhead]]]]].
      change (match replace_nf r A sigma,replace_nf r B (transpose sigma) with
        Some x,Some y=>Some (Π x y)|_,_=>None end=Some V) in EV.
      rewrite EA,EB in EV; injection EV as EV; subst V.
      destruct (IHU Hu m D sigma WD HE) as [U [V [EU [EV [[PU'] HUhead]]]]].
      rewrite EA in EV; injection EV as EV; subst V.
      destruct (IHC HNC m D sigma WD HE) as [C' [V [EC' [EV [[PC'] HChead]]]]].
      change (Some (𝓤 b)=Some V) in EV; injection EV as EV; subst V.
      pose proof (replacement_normal _ _ _ _ _ _ Hf (environment_normal _ _ _ _ HE) EF) as HFN.
      pose proof (replacement_normal _ _ _ _ _ _ Hu (environment_normal _ _ _ _ HE) EU) as HUN.
      pose proof (replacement_normal _ _ _ _ _ _ HNC (environment_normal _ _ _ _ HE) EC') as HCN.
      destruct (naturality_exists r r r _ _ B u C dc sigma C' B' U HB Hu
        (environment_normal _ _ _ _ HE) EC EC' EB EU) as [e [Ee Ebound]].
      destruct (isLambda F) eqn:HFL.
      + destruct (product_grade_bound _ _ _ _ _ _ _ (HFhead Hnf eq_refl) HA PA PB) as [Har Hbr].
        destruct r as [|q]; [lia|].
        destruct F; try discriminate HFL.
        apply andb_true_iff in HFN as [HAnn Hbody].
        destruct (normal_lambda_body _ _ _ _ _ _ PF' HAnn) as [EAnn [Pbody]]; subst F1.
        pose proof (single_environment q _ D A' U a PA' HA' PU' HUN (ltac:(lia))) as ES.
        destruct (Lower q (Nat.lt_succ_diag_r q) _ _ _ _ Pbody Hbody _ D _ WD ES)
          as [v [V [Ev [EV [[Pv] Hvhead]]]]].
        pose proof (replacement_readback q _ _ B' _ V
          (type_normal _ _ _ _ Pbody) (environment_normal _ _ _ _ ES) EV) as RV.
        assert (EV' : V=C') by (eapply (proj1 script_unique); [exact RV|exact Ee]); subst V.
        exists v,C'; split.
        * change (match replace_nf (S q) f sigma,replace_nf (S q) u sigma with
            Some x,Some y=>apply_nf (S q) _ x y|_,_=>None end=Some v).
          rewrite EF,EU; change (subst_nf q 0 m F2 U=Some v).
          rewrite subst_nf_replace; exact Ev.
        * split; [exact EC'|]; split; [constructor; exact Pv|].
          intros _ _; exists b; split; [exact Hbr|constructor; exact PC].
      + exists (app F U),C'; split.
        * change (match replace_nf r f sigma,replace_nf r u sigma with
            Some x,Some y=>apply_nf r _ x y|_,_=>None end=Some (app F U)).
          rewrite EF,EU; apply apply_neutral,HFL.
        * split; [exact EC'|]; split; [|discriminate].
          constructor; exact (typ_application D F U A' B' C' (quote U) U a b e
            PF' PU' PU' PA' PB' PC' HCN
            (proj2 (quote_normal _ _ HUN)) Ee).
  }
  exact (proj2 H).
Qed.

Theorem hereditary r : Hereditary r.
Proof. induction r using lt_wf_ind; apply hereditary_step; exact H. Qed.

Corollary sorted_replacement r n (G : Ctx nat n) t a :
  typ G t (𝓤 a) -> normalb t=true -> forall m (D : Ctx nat m) sigma,
  wf D -> Environment r G D sigma ->
  exists v, replace_nf r t sigma=Some v /\ normalb v=true /\ inhabited (typ D v (𝓤 a)).
Proof.
  intros PT HT m D sigma WD E.
  destruct (hereditary r _ _ _ _ PT HT _ _ _ WD E) as [v [V [Ev [EV [PV HH]]]]].
  change (Some (𝓤 a)=Some V) in EV; injection EV as EV; subst V.
  exists v; split; [exact Ev|]; split; [|exact PV].
  exact (replacement_normal _ _ _ _ _ _ HT (environment_normal _ _ _ _ E) Ev).
Qed.

Corollary single_typed r n (D : Ctx nat n) A u t T a :
  typ D A (𝓤 a) -> normalb A=true -> typ D u A -> normalb u=true -> a<=r ->
  typ (D & A) t T -> normalb t=true ->
  exists v V, subst_nf r 0 n t u=Some v /\ subst_nf r 0 n T u=Some V /\
    inhabited (typ D v V).
Proof.
  intros PA HA PU HU Har PT HT.
  pose proof (single_environment r n D A u a PA HA PU HU Har) as E.
  destruct (hereditary r _ _ _ _ PT HT n D _
    (NormalizedTypeStructure.NormalizedTypeStructure.context_of_typ PU) E)
    as [v [V [Ev [EV [PV Hhead]]]]].
  exists v,V; rewrite !subst_nf_replace; auto.
Qed.

Theorem normal_application q n (D : Ctx nat n) f u A B a b :
  typ D f (Π A B) -> normalb f=true -> typ D u A -> normalb u=true ->
  typ D A (𝓤 a) -> typ (D & A) B (𝓤 b) -> a<=q ->
  exists v C, apply_nf (S q) n f u=Some v /\ subst_nf q 0 n B u=Some C /\
    inhabited (typ D v C).
Proof.
  intros PF HF PU HU PA PB Ha.
  pose proof (type_normal _ _ _ _ PF) as HP; apply andb_true_iff in HP as [HA HB].
  destruct (single_typed q n D A u B (𝓤 b) a PA HA PU HU Ha PB HB)
    as [C [V [EC [EV [PC]]]]].
  rewrite subst_nf_replace in EV.
  change (Some (𝓤 b)=Some V) in EV; injection EV as EV; subst V.
  pose proof (single_environment q n D A u a PA HA PU HU Ha) as E.
  pose proof EC as ER; rewrite subst_nf_replace in ER.
  pose proof (replacement_readback q _ _ _ _ _ HB (environment_normal _ _ _ _ E) ER) as RC.
  pose proof (replacement_normal q _ _ _ _ _ HB (environment_normal _ _ _ _ E) ER) as HC.
  destruct (isLambda f) eqn:HL.
  - destruct f; try discriminate HL; apply andb_true_iff in HF as [HAnn Hbody].
    destruct (normal_lambda_body _ _ _ _ _ _ PF HAnn) as [EA [Pt]]; subst f1.
    destruct (single_typed q n D A u f2 B a PA HA PU HU Ha Pt Hbody)
      as [v [V [Ev [EV [Pv]]]]].
    rewrite EC in EV; injection EV as EV; subst V.
    exists v,C; split; [exact Ev|]; split; [exact EC|constructor; exact Pv].
  - exists (app f u),C; split; [apply apply_neutral,HL|]; split; [exact EC|].
    constructor; exact (typ_application D f u A B C (quote u) u a b
      (replacement_script q B (@push nat 0 n u)) PF PU PU PA PB PC HC
      (proj2 (quote_normal _ _ HU)) RC).
Qed.

End NormalizedHereditarySubstitution.
Print Assumptions NormalizedHereditarySubstitution.normal_read_identity.
Print Assumptions NormalizedHereditarySubstitution.product_grade_bound.
Print Assumptions NormalizedHereditarySubstitution.normal_lambda_body.
Print Assumptions NormalizedHereditarySubstitution.hereditary_step.
Print Assumptions NormalizedHereditarySubstitution.hereditary.
Print Assumptions NormalizedHereditarySubstitution.sorted_replacement.
Print Assumptions NormalizedHereditarySubstitution.single_typed.
Print Assumptions NormalizedHereditarySubstitution.normal_application.
