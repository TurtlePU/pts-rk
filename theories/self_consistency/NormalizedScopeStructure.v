(** Scope control for renaming and classifiers from original input evidence.
    The output proof size is never a premise or a tower-height parameter. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import CertificateRenaming PositiveNormalizationMemory
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedTypeJudgments
  NormalizedTypeStructure NormalizedTypeRenaming NormalizedTypeClassifier
  NormalizedTypingMemory NormalizedScopeFields.
Module NormalizedScopeStructure.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeRenaming.NormalizedTypeRenaming NormalizedTypeClassifier.NormalizedTypeClassifier
  NormalizedTypingMemory.NormalizedTypingMemory NormalizedScopeFields.NormalizedScopeFields.

Theorem scope_size :
  (forall n (G:Ctx nat n) (W:wf G),context_scopes W<=n+wf_size W) /\
  (forall n (G:Ctx nat n) t T (P:typ G t T),typing_scopes P<=n+typ_size P).
Proof. apply judgment_induction;intros;cbn [context_scopes typing_scopes wf_size typ_size];lia. Qed.

Theorem size_memory :
  (forall n (G:Ctx nat n) (W:wf G),wf_size W<=memory_nodes (context_memory W)) /\
  (forall n (G:Ctx nat n) t T (P:typ G t T),typ_size P<=memory_nodes (typing_memory P)).
Proof.
  apply judgment_induction;intros;cbn [wf_size typ_size context_memory typing_memory memory_nodes];
    try (unfold memory_shift;rewrite memory_rename_nodes);lia.
Qed.

Theorem renaming_exists fuel : forall n (G:Ctx nat n) t T (P:typ G t T),
  typ_size P<fuel -> forall m (D:Ctx nat m) (rho:Fin n->Fin m) (WD:wf D) K,
  CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  m+typ_size P<=K -> context_scopes WD<=K ->
  exists Q:typ D (rename rho t) (rename rho T),typing_scopes Q<=K.
Proof.
  induction fuel as [|fuel IH];intros n G t T P HS m D rho WD K HL HF HW;[lia|].
  destruct P as [n G i W|n G i W|
    n G Ann B A da a b PAnn HR PB|
    n G Ann t A B da a b PAnn HR PA PB HNB Pt|
    n G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR EC];
    cbn [typ_size] in HS;cbn [typ_size] in HF;cbn [rename].
  - exists (typ_sort D i WD);cbn [typing_scopes];lia.
  - rewrite <-HL;exists (typ_variable D (rho i) WD).
    cbn [typing_scopes];lia.
  - pose proof (body_domain_smaller _ _ _ _ _ PB) as HSize.
    destruct (body_domain _ _ _ _ _ PB) as [aN PN] eqn:EN;
      cbn [projT2] in HSize.
    change (typ_size PN<typ_size PB) in HSize.
    destruct (IH _ _ _ _ PN ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PN' HPN].
    assert (HN:normalb (rename rho A)=true)
      by (apply normal_rename;exact (proj1 (proj1 readback_formed _ _ _ _ HR))).
    pose (WN:=wf_extend D (rename rho A) aN PN' HN).
    assert (HWN:context_scopes WN<=K) by
      (change (Nat.max (S m) (typing_scopes PN')<=K);apply Nat.max_lub;lia).
    destruct (IH _ _ _ _ PAnn ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PAnn' HAnn].
    destruct (IH _ _ _ _ PB ltac:(lia) _ _ (weak rho) WN K
      (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)
      ltac:(lia) HWN) as [PB' HB].
    assert (ER:readN (rename rho Ann) da=Some (rename rho A))
      by (rewrite (proj1 readback_rename),HR;reflexivity).
    exists (typ_product D (rename rho Ann) (rename (weak rho) B) (rename rho A) da a b PAnn' ER PB').
    change (Nat.max m (Nat.max (typing_scopes PAnn') (typing_scopes PB'))<=K);lia.
  - destruct (IH _ _ _ _ PA ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PA' HA].
    assert (HN:normalb (rename rho A)=true)
      by (apply normal_rename;exact (proj1 (proj1 readback_formed _ _ _ _ HR))).
    pose (WN:=wf_extend D (rename rho A) a PA' HN).
    assert (HWN:context_scopes WN<=K) by
      (change (Nat.max (S m) (typing_scopes PA')<=K);apply Nat.max_lub;lia).
    destruct (IH _ _ _ _ PAnn ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PAnn' HAnn].
    destruct (IH _ _ _ _ PB ltac:(lia) _ _ (weak rho) WN K
      (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)
      ltac:(lia) HWN) as [PB' HB].
    destruct (IH _ _ _ _ Pt ltac:(lia) _ _ (weak rho) WN K
      (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)
      ltac:(lia) HWN) as [Pt' Ht].
    assert (ER:readN (rename rho Ann) da=Some (rename rho A))
      by (rewrite (proj1 readback_rename),HR;reflexivity).
    exists (typ_lambda D (rename rho Ann) (rename (weak rho) t) (rename rho A)
      (rename (weak rho) B) da a b PAnn' ER PA' PB' (normal_rename _ _ _ _ HNB) Pt').
    change (Nat.max m (Nat.max (typing_scopes PAnn') (Nat.max (typing_scopes PA')
      (Nat.max (typing_scopes PB') (typing_scopes Pt'))))<=K);lia.
  - destruct (IH _ _ _ _ PA ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PA' HA].
    assert (HN:normalb (rename rho A)=true) by (apply normal_rename;exact (type_normal _ _ _ _ Pu)).
    pose (WN:=wf_extend D (rename rho A) a PA' HN).
    assert (HWN:context_scopes WN<=K) by
      (change (Nat.max (S m) (typing_scopes PA')<=K);apply Nat.max_lub;lia).
    destruct (IH _ _ _ _ Pf ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [Pf' Hf].
    destruct (IH _ _ _ _ Pu ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [Pu' Hu].
    destruct (IH _ _ _ _ PUN ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PUN' HUN].
    destruct (IH _ _ _ _ PB ltac:(lia) _ _ (weak rho) WN K
      (CertificateRenaming.CertificateRenaming.lookup_renaming_lift _ _ _ _ _ _ HL)
      ltac:(lia) HWN) as [PB' HB].
    destruct (IH _ _ _ _ PC ltac:(lia) _ _ rho WD K HL ltac:(lia) HW) as [PC' HC].
    assert (ER:readN (rename rho u) du=Some (rename rho U))
      by (rewrite (proj1 readback_rename),HR;reflexivity).
    assert (ES:readN (subst (rename (weak rho) B) (rename rho U)) dc=Some (rename rho C))
      by (rewrite <-rename_subst,(proj1 readback_rename),EC;reflexivity).
    exists (typ_application D (rename rho f) (rename rho u) (rename rho A)
      (rename (weak rho) B) (rename rho C) du (rename rho U) a b dc
      Pf' Pu' PUN' PA' PB' PC' (normal_rename _ _ _ _ HNC) ER ES).
    change (Nat.max m (Nat.max (typing_scopes Pf') (Nat.max (typing_scopes Pu')
      (Nat.max (typing_scopes PUN') (Nat.max (typing_scopes PA')
        (Nat.max (typing_scopes PB') (typing_scopes PC'))))))<=K);lia.
Qed.

Theorem renamed_scopes n (G:Ctx nat n) t T (P:typ G t T) m (D:Ctx nat m) rho (WD:wf D) K :
  CertificateRenaming.CertificateRenaming.lookup_renaming G D rho ->
  m+typ_size P<=K -> context_scopes WD<=K ->
  forall Q:typ D (rename rho t) (rename rho T),typing_scopes Q<=K.
Proof.
  intros HL HP HW Q;destruct (renaming_exists (S (typ_size P)) _ _ _ _ P
    (Nat.lt_succ_diag_r _) _ _ _ WD K HL HP HW) as [Q' HQ].
  rewrite (actual_typing _ _ _ _ _ Q Q');exact HQ.
Qed.

Theorem lookup_origin n : forall (G:Ctx nat n) (W:wf G) i,
  exists m (D:Ctx nat m) A a (PA:typ D A (𝓤 a)) (rho:Fin m->Fin n),
    CertificateRenaming.CertificateRenaming.lookup_renaming D G rho /\
    G!!i=rename rho A /\ typ_size PA<=wf_size W.
Proof.
  induction n as [|n IH];intros G W i;[dependent elimination i|].
  dependent elimination W as [wf_extend G A a PA HA].
  dependent elimination i as [fzero|fsucc i].
  - exists n,G,A,a,PA,fsucc;split;[intro j;reflexivity|].
    split;[reflexivity|cbn [wf_size];lia].
  - destruct (IH G (context_of_typ PA) i) as [m [D [B [b [PB [rho [HL [EE HS]]]]]]]].
    exists m,D,B,b,PB,(fun j=>fsucc (rho j));split.
    + intro j;change (shift (G!!rho j)=rename (fun j=>fsucc (rho j)) (D!!j)).
      rewrite HL;unfold shift;rewrite rename_comp;reflexivity.
    + split.
      * change (shift (G!!i)=rename (fun j=>fsucc (rho j)) B).
        rewrite EE;unfold shift;rewrite rename_comp;reflexivity.
      * pose proof (proj2 context_size _ _ _ _ PA);cbn [wf_size];lia.
Qed.

Theorem lookup_exists n (G:Ctx nat n) (W:wf G) i :
  exists a (Q:typ G (G!!i) (𝓤 a)),typing_scopes Q<=n+wf_size W.
Proof.
  destruct (lookup_origin _ _ W i) as [m [D [A [a [PA [rho [HL [EE HS]]]]]]]].
  pose proof (proj1 scope_size _ _ W) as HW.
  destruct (renaming_exists (S (typ_size PA)) _ _ _ _ PA (Nat.lt_succ_diag_r _)
    n G rho W (n+wf_size W) HL ltac:(lia) HW) as [Q HQ].
  change (typ G (rename rho A) (𝓤 a)) in Q.
  rewrite EE;exists a,Q;exact HQ.
Qed.
Theorem lookup_scopes n (G:Ctx nat n) (W:wf G) i a (P:typ G (G!!i) (𝓤 a)) :
  typing_scopes P<=n+wf_size W.
Proof.
  destruct (lookup_exists _ _ W i) as [b [Q HQ]].
  rewrite (actual_typing _ _ _ _ _ P Q);exact HQ.
Qed.

Theorem classifier_exists n (G:Ctx nat n) t T (P:typ G t T) :
  exists r (Q:typ G T (𝓤 r)),typing_scopes Q<=n+typ_size P.
Proof.
  destruct P as [n G i W|n G i W|
    n G Ann B A da a b PAnn HR PB|
    n G Ann t A B da a b PAnn HR PA PB HNB Pt|
    n G f u A B C du U a b dc Pf Pu PUN PA PB PC HNC HR EC].
  - exists 0,(typ_sort G 0 W);pose proof (proj1 scope_size _ _ W).
    cbn [typing_scopes typ_size];lia.
  - destruct (lookup_exists _ G W i) as [a [Q HQ]].
    exists a,Q;cbn [typ_size];lia.
  - exists 0,(typ_sort G (Nat.max (S a) b) (context_of_typ PAnn)).
    pose proof (proj1 scope_size _ _ (context_of_typ PAnn)).
    pose proof (proj2 context_size _ _ _ _ PAnn);cbn [typing_scopes typ_size];lia.
  - pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
    exists (Nat.max (S a) b),(typ_product G A B A (quote A) a b PA (proj2 (quote_normal _ _ HA)) PB).
    pose proof (proj2 scope_size _ _ _ _ PA);pose proof (proj2 scope_size _ _ _ _ PB).
    cbn [typing_scopes typ_size];lia.
  - exists b,PC;pose proof (proj2 scope_size _ _ _ _ PC);cbn [typ_size];lia.
Qed.
Theorem classifier_scopes n (G:Ctx nat n) t T (P:typ G t T) r (Q:typ G T (𝓤 r)) :
  typing_scopes Q<=n+memory_nodes (typing_memory P).
Proof.
  destruct (classifier_exists _ _ _ _ P) as [s [Q' HQ]].
  rewrite (actual_typing _ _ _ _ _ Q Q');pose proof (proj2 size_memory _ _ _ _ P);lia.
Qed.

End NormalizedScopeStructure.
Print Assumptions NormalizedScopeStructure.scope_size.
Print Assumptions NormalizedScopeStructure.size_memory.
Print Assumptions NormalizedScopeStructure.renaming_exists.
Print Assumptions NormalizedScopeStructure.renamed_scopes.
Print Assumptions NormalizedScopeStructure.lookup_origin.
Print Assumptions NormalizedScopeStructure.lookup_exists.
Print Assumptions NormalizedScopeStructure.lookup_scopes.
Print Assumptions NormalizedScopeStructure.classifier_exists.
Print Assumptions NormalizedScopeStructure.classifier_scopes.
