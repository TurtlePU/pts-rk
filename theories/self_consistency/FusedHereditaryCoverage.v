(** Joint induction over worker rank and the input typing derivation.
    Original rank safety bounds the substituted memory before hereditary
    computation. Its coverage follows the same structural and rank calls
    as construction of the normal subject and classifier. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Arith.Wf_nat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryBounds
  MemoryPruning MemoryFieldCoverage MemoryNormalCoverage MemoryNormalResults
  PositiveNormalizationReadback PositiveNormalizationReadbackWorkers NormalizationReadbackScripts
  NormalFormAlgebra NormalTypeSubstitutionReadback NormalizedTypeJudgments NormalizedTypeStructure
  NormalTypeEnvironments NormalizedHereditarySubstitution TypingMemoryCarrier
  NormalizedTypingMemory NormalizedLeanMemory NormalizedLeanOperations NormalizedLeanEnvironments.
From PTSrk Require Import Preservation Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Morphisms Safety.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemoryTyping
  PositiveNormalizationMemorySafety NormalizedNativeProfile NormalizedEnvironmentSafety
  TypedWorkerOriginMemory NormalizedLeanRenaming NormalizedTypeRenaming
  MemoryScopeCoverage NormalizedScopeFields NormalizedReadbackScopes.
Module FusedHereditaryCoverage.
Import PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  NormalizedNativeProfile.NormalizedNativeProfile
  NormalizedEnvironmentSafety.NormalizedEnvironmentSafety NormalizedLeanRenaming.NormalizedLeanRenaming NormalizedTypeRenaming.NormalizedTypeRenaming.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds
  MemoryFieldCoverage.MemoryFieldCoverage MemoryNormalCoverage.MemoryNormalCoverage
  MemoryNormalResults.MemoryNormalResults
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalFormAlgebra.NormalFormAlgebra
  NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalTypeEnvironments.NormalTypeEnvironments NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  TypingMemoryCarrier.TypingMemoryCarrier
  NormalizedTypingMemory.NormalizedTypingMemory
  NormalizedLeanMemory.NormalizedLeanMemory NormalizedLeanOperations.NormalizedLeanOperations
  NormalizedLeanEnvironments.NormalizedLeanEnvironments.


Lemma pruned_garbage n (m p : memory n) : MemoryPruning.pruning m p ->
  forall G r, GarbageSafe G p r -> GarbageSafe G m r.
Proof.
  intro HP; induction HP; intros G r HG; cbn [GarbageSafe] in *; try exact I.
  - destruct HG as [HA HB]; split; [apply IHHP1,HA|].
    rewrite (MemoryPruning.erasure _ _ _ HP1); apply IHHP2,HB.
  - destruct HG as [HA HB]; split; [apply IHHP1,HA|].
    rewrite (MemoryPruning.erasure _ _ _ HP1); apply IHHP2,HB.
  - destruct HG as [HF HU]; split; [apply IHHP1,HF|apply IHHP2,HU].
  - destruct HG as [HM [HB HT]]; split; [apply IHHP1,HM|]; split; [apply IHHP2,HB|].
    rewrite (MemoryPruning.erasure _ _ _ HP2); exact HT.
  - apply IHHP,(proj1 HG).
Qed.

Lemma lean_garbage n (G:Ctx nat n) t T (P:typ G t T) r : GarbageSafe G (lean P) r.
Proof.
  apply (pruned_garbage _ _ _ (lean_pruned _ _ _ _ P)).
  apply TypedWorkerOriginMemory.retained_garbage.
Qed.

Lemma derived_normal r k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T) mu :
  normalb t=true -> wf D -> Environment r G D (fun i=>erase (mu i)) ->
  (forall i,GarbageSafe D (mu i) r) ->
  memory_normal (memory_rounds (S r) (memory_replace mu (lean P)))=true.
Proof.
  intros HN WD E HI. pose (WG:=context_of_typ P).
  destruct (context_original _ _ _ _ P) as [NG].
  destruct (proj1 original_typing _ _ WD) as [ND].
  pose proof (normal_environment_typed _ _ _ _ _ _ WG E) as typed.
  pose proof (normal_environment_safe _ _ _ _ _ _ WG WD E) as grades.
  assert (term : @Typing.typ nat RankSorts k G (erase (lean P)) T).
  { rewrite lean_erasure; exact (typed_original _ _ _ _ P). }
  eapply rank_safe_memory_normal; [exact ND| |].
  - rewrite erase_replace; eapply typing_replace; eassumption.
  - apply (memory_safe_replace _ _ _ _ _ _ _ _ NG ND term typed grades HI).
    split; [rewrite lean_erasure; apply normal_rank_safe,HN|apply lean_garbage].
Qed.

Lemma embedded_normal_root r k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T) mu sigma :
  normalb t=true -> wf D -> Environment r G D sigma ->
  (forall i,erase (mu i)=sigma i) -> (forall i,GarbageSafe D (mu i) r) ->
  memory_normal (memory_rounds (S r) (memory_replace mu (embed t)))=true.
Proof.
  intros HN WD E HE HI. eapply MemoryPruning.normal; [apply MemoryPruning.rounds,MemoryPruning.replaced;
    [apply (embed_pruned_lean _ _ _ _ P)|intro i;apply MemoryPruning.reflexive]|].
  exact (derived_normal _ _ _ _ _ _ _ P mu HN WD (environment_ext _ _ _ _ _ _ _ HE E) HI).
Qed.

Lemma shifted_garbage r k n (G:Ctx nat k) (D:Ctx nat n) sigma (mu:Fin k->memory n) A a
  (PA:typ D A (𝓤 a)) : Environment r G D sigma ->
  (forall i,erase (mu i)=sigma i) -> (forall i,GarbageSafe D (mu i) r) ->
  forall i,GarbageSafe (D&A) (memory_transpose mu i) r.
Proof.
  intros E HE HS i;dependent elimination i as [fzero|fsucc i]; [exact I|].
  destruct (environment_typed _ _ _ _ E i) as [T [_ [PT]]].
  destruct (context_original _ _ _ _ PA) as [ND].
  eapply garbage_shift; [exact ND| |exact (typed_original _ _ _ _ PA)|apply HS].
  rewrite HE; exact (typed_original _ _ _ _ PT).
Qed.

Lemma single_garbage r n (D:Ctx nat n) u A (PU:typ D u A) : normalb u=true ->
  forall i,GarbageSafe D (single_memory (canonical PU) i) r.
Proof.
  intros HU i;dependent elimination i; [|exact I]. unfold canonical.
  destruct (context_original _ _ _ _ PU) as [ND].
  eapply PositiveNormalizationMemorySafety.pass_garbage_safe; [exact ND| |].
  - rewrite lean_erasure; exact (typed_original _ _ _ _ PU).
  - split; [rewrite lean_erasure;apply normal_rank_safe,HU|apply lean_garbage].
Qed.
Lemma lifted_images r k n (G:Ctx nat k) (D:Ctx nat n) sigma mu A A' a
  (PA:typ G A (𝓤 a)) (PA':typ D A' (𝓤 a)) :
  normalb A=true -> normalb A'=true -> Environment r G D sigma ->
  replace_nf r A sigma=Some A' ->
  (forall i,erase (mu i)=sigma i) -> (forall i,GarbageSafe D (mu i) r) ->
  CoveredImages r G D sigma mu ->
  CoveredImages r (G&A) (D&A') (transpose sigma) (memory_transpose mu).
Proof.
  intros HA HA' E EA HE HS HC i T Q;dependent elimination i as [fzero|fsucc i].
  - pose (W':=wf_extend D A' a PA' HA').
    rewrite (canonical_unique _ _ _ _ _ Q (typ_variable (D&A') fzero W')).
    assert (HN:memory_normal (memory_rounds (S r) (memory_replace mu (embed A)))=true)
      by (exact (embedded_normal_root _ _ _ _ _ _ _ PA _ _ HA (context_of_typ PA') E HE HS)).
    pose proof (replaced_erasure r _ _ A sigma mu A' (S r) HA
      (environment_normal _ _ _ _ E) HE EA HN) as ER.
    unfold resource;cbn [index memory_transpose fin_match];rewrite shifted_replacement,rounds_keep.
    unfold memory_shift;rewrite rounds_rename,(normal_rounds _ (MVar fzero) (S r) eq_refl).
    change (covers (canonical (typ_variable (D&A') fzero W'))
      (Keep (MVar fzero) (memory_rename fsucc (memory_rounds (S r) (memory_replace mu (embed A)))))).
    apply canonical_covered.
    + change (covers (Keep (MVar fzero) (embed (shift A')))
        (Keep (MVar fzero) (memory_rename fsucc (memory_rounds (S r) (memory_replace mu (embed A)))))).
      apply cover_keep;[apply reflexive|].
      unfold shift;rewrite <-embedded_rename,ER;apply MemoryFieldCoverage.MemoryFieldCoverage.renamed,
        cover_pruned,MemoryPruning.MemoryPruning.embedded_erasure.
    + cbn [memory_normal];rewrite normal_rename_memory;exact HN.
  - destruct (environment_typed _ _ _ _ E i) as [V [EV [P]]].
    change (typ (D&A') (shift (sigma i)) T) in Q.
    change (covers (canonical Q) (memory_rounds (S r) (resource (G&A) (memory_transpose mu) (fsucc i)))).
    rewrite (canonical_unique _ _ _ _ _ Q (weakened _ _ _ _ P _ _ PA' HA')).
    rewrite canonical_weakened by (apply (environment_normal _ _ _ _ E)).
    rewrite lifted_old_resource;unfold memory_shift;rewrite rounds_rename;
      apply MemoryFieldCoverage.MemoryFieldCoverage.renamed,HC.
Qed.

Definition CoverageSpec r {k} (G:Ctx nat k) t T (P:typ G t T) : Prop :=
  normalb t=true -> forall n (D:Ctx nat n) sigma mu,
  wf D -> Environment r G D sigma -> (forall i,erase (mu i)=sigma i) ->
  (forall i,GarbageSafe D (mu i) r) -> CoveredImages r G D sigma mu ->
  forall v V (Q:typ D v V),replace_nf r t sigma=Some v ->
  covers (canonical Q) (memory_rounds (S r) (memory_replace mu (lean P))).

Definition joint r {n} (G:Ctx nat n) t T (P:typ G t T) :=
  SubstitutionSpec r G t T /\ CoverageSpec r G t T P.

Lemma sorted_subcall r n (G:Ctx nat n) t a :
  SubstitutionSpec r G t (𝓤 a) -> normalb t=true ->
  forall m (D:Ctx nat m) sigma,wf D -> Environment r G D sigma ->
    exists v,replace_nf r t sigma=Some v /\ normalb v=true /\ inhabited (typ D v (𝓤 a)).
Proof.
  intros ih HN m D sigma WD E.
  destruct (ih HN m D sigma WD E) as [v [V [Ev [EV [PV _]]]]].
  change (Some (𝓤 a)=Some V) in EV; injection EV as <-.
  exists v; split; [exact Ev|]. split; [|exact PV].
  exact (replacement_normal _ _ _ _ _ _ HN (environment_normal _ _ _ _ E) Ev).
Qed.


(** Before the lower call, its normalized input memory is covered by the
    parent's normalized application memory. Original typing normalizes this
    memory independently of computation on the generated body. *)
Definition body_origin q {n D A body B u} (PB:@typ (S n) (D&A) body B) (PU:typ D u A) :=
  memory_rounds (S q) (memory_subst (lean PB) (canonical PU)).

Theorem beta_before_lower q n (D:Ctx nat n) A a u body B
  (PA:typ D A (𝓤 a)) (PU:typ D u A) (PB:typ (D&A) body B)
  (f x ann classifier:memory n) :
  normalb A=true -> normalb u=true -> normalb body=true -> a<=q ->
  covers (Keep (MLam ann (canonical PB)) classifier) (memory_rounds (S(S q)) f) ->
  covers (canonical PU) (memory_rounds (S(S q)) x) ->
  memory_normal (memory_rounds (S(S q)) (MApp f x))=true ->
  memory_normal ann=true -> memory_normal classifier=true ->
  covers (body_origin q PB PU) (memory_rounds (S(S q)) (MApp f x)).
Proof.
  intros HA HU HB aq HF HX Hroot Hann HT.
  pose (E:=single_environment q _ D A u a PA HA PU HU aq).
  pose (mu:=single_memory (canonical PU)).
  pose (HE:=single_erasure _ _ _ _ PU HU).
  assert (HN:memory_normal (body_origin q PB PU)=true).
  { apply (derived_normal q _ _ _ _ _ _ PB mu HB (context_of_typ PU)
      (environment_ext _ _ _ _ _ _ _ HE E) (single_garbage q _ _ _ _ PU HU)). }
  assert (HR:memory_reduces n (memory_subst (canonical PB) (canonical PU)) (body_origin q PB PU)).
  { apply (reaches_normal _ (memory_subst (lean PB) (canonical PU)) (body_origin q PB PU)).
    - apply memory_rounds_reduces.
    - exact HN.
    - apply reduction_replaced,pass_reduces. }
  eapply beta_result; [exact HF|exact HX|exact Hroot|exact Hann|exact HT|apply canonical_normal,HU|
    exact HR|exact HN|apply reflexive].
Qed.

Theorem joint_step r :
  (forall q,q<r -> forall n (G:Ctx nat n) t T (P:typ G t T),joint q G t T P) ->
  forall n (G:Ctx nat n) t T (P:typ G t T),joint r G t T P.
Proof.
  intro Lower.
  assert (H:(forall n (G:Ctx nat n),wf G->True) /\
    (forall n (G:Ctx nat n) t T (P:typ G t T),joint r G t T P)).
  { apply judgment_induction.
    - exact I.
    - intros; exact I.
    - intros k G i W IW.
      split.
      { intros HN m D sigma WD HE.
        exists (𝓤 i),(𝓤 0); split; [reflexivity|]; split; [reflexivity|]; split.
        + constructor; exact (typ_sort D i WD).
        + discriminate. }
      { intros HN n D sigma mu WD E HE HS HC v V Q EV.
        change (Some (𝓤 i)=Some v) in EV;injection EV as EV;subst v.
        rewrite (canonical_unique _ _ _ _ _ Q (typ_sort D i WD)).
        change (@covers n (Keep (MSort i) (MSort 0)) (memory_rounds (S r) (Keep (MSort i) (MSort 0)))).
        rewrite normal_rounds by reflexivity;apply reflexive. }
    - intros k G i W IW.
      split.
      { intros HN m D sigma WD HE.
        destruct (environment_typed _ _ _ _ HE i) as [T [ET Pt]].
        exists (sigma i),T; split; [reflexivity|]; split; [exact ET|]; split; [exact Pt|].
        intros _ HL; exact (environment_lambda _ _ _ _ HE i HL). }
      { intros HN n D sigma mu WD E HE HS HC v V Q EV.
        change (Some (sigma i)=Some v) in EV;injection EV as EV;subst v.
        exact (HC i V Q). }
    - intros k G Ann B A da a b PAnn IHAnn HR PB IHB.
      destruct IHAnn as [IH_annotation_typing IH_annotation_coverage].
      destruct IHB as [IH_codomain_typing IH_codomain_coverage].
      split.
      { intros HN m D sigma WD HE.
        apply andb_true_iff in HN as [HAnn HB].
        pose proof (normal_read_identity _ _ _ _ HAnn HR) as EA; subst A.
        destruct (IH_annotation_typing HAnn m D sigma WD HE) as [A' [V [EA [EV [[PA'] HAhead]]]]].
        change (Some (𝓤 a)=Some V) in EV; injection EV as EV; subst V.
        pose proof (replacement_normal _ _ _ _ _ _ HAnn (environment_normal _ _ _ _ HE) EA) as HA'.
        pose proof (lifted_environment _ _ _ _ _ _ _ _ _ HE PAnn HAnn EA PA') as EL.
        pose (WL := wf_extend D A' a PA' HA').
        destruct (IH_codomain_typing HB _ _ _ WL EL) as [B' [V [EB [EV [[PB'] HBhead]]]]].
        change (Some (𝓤 b)=Some V) in EV; injection EV as EV; subst V.
        exists (Π A' B'),(𝓤 (Nat.max (S a) b)); split.
        + change (match replace_nf r Ann sigma,replace_nf r B (transpose sigma) with
            Some x,Some y=>Some (Π x y)|_,_=>None end=Some (Π A' B')).
          now rewrite EA,EB.
        + split; [reflexivity|]; split.
          * constructor; exact (typ_product D A' B' A' (quote A') a b PA'
              (proj2 (quote_normal _ _ HA')) PB').
          * discriminate. }
      { intros HN n D sigma mu WD E HE HS HC v V Q EV.
        apply andb_true_iff in HN as [HAnn HB].
        assert (Ann=A) by (eapply normal_read_identity;eassumption);subst A.
        destruct (sorted_subcall r _ _ _ _ IH_annotation_typing HAnn _ D sigma WD E) as [A' [EA [HA' [PA']]]].
        pose (EL:=lifted_environment _ _ _ _ _ _ _ _ _ E PAnn HAnn EA PA').
        pose (WL:=wf_extend D A' a PA' HA').
        pose (HEL:=transpose_erasure _ _ mu sigma HE).
        pose (HSL:=shifted_garbage _ _ _ _ _ _ mu A' a PA' E HE HS).
        pose (HCL:=lifted_images _ _ _ _ _ _ _ _ _ _ PAnn PA' HAnn HA' E EA HE HS HC).
        destruct (sorted_subcall r _ _ _ _ IH_codomain_typing HB _ _ _ WL EL) as [B' [EB [HB' [PB']]]].
        change (match replace_nf r Ann sigma,replace_nf r B (transpose sigma) with
          Some x,Some y=>Some (Π x y)|_,_=>None end=Some v) in EV.
        rewrite EA,EB in EV;injection EV as EV;subst v.
        pose (Out:=typ_product D A' B' A' (quote A') a b PA' (proj2 (quote_normal _ _ HA')) PB').
        rewrite (canonical_unique _ _ _ _ _ Q Out);unfold Out.
        change (covers (Keep (MPi (canonical PA') (canonical PB'))
          (Keep (MSort (Nat.max (S a) b)) (memory_pass (embed A'))))
          (memory_rounds (S r) (Keep (MPi (memory_replace mu (lean PAnn))
            (memory_replace (memory_transpose mu) (lean PB)))
            (Keep (MSort (Nat.max (S a) b)) (memory_replace mu (embed Ann)))))).
        rewrite rounds_keep,rounds_pi,rounds_keep.
        apply cover_keep.
        + apply cover_pi;[exact (IH_annotation_coverage HAnn _ _ _ _ WD E HE HS HC _ _ PA' EA)|
            exact (IH_codomain_coverage HB _ _ _ _ WL EL HEL HSL HCL _ _ PB' EB)].
        + apply cover_keep;[rewrite normal_rounds by reflexivity;apply reflexive|].
          rewrite normal_pass by (rewrite embedded_normal;exact HA').
          pose proof (embedded_normal_root _ _ _ _ _ _ _ PAnn _ _ HAnn WD E HE HS) as HM.
          rewrite (replaced_erasure _ _ _ _ _ _ _ _ HAnn (environment_normal _ _ _ _ E) HE EA HM).
          apply cover_pruned,MemoryPruning.MemoryPruning.embedded_erasure. }
    - intros k G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt.
      destruct IHAnn as [IH_annotation_typing IH_annotation_coverage].
      destruct IHA as [IH_domain_typing IH_domain_coverage].
      destruct IHB as [IH_codomain_typing IH_codomain_coverage].
      destruct IHt as [IH_body_typing IH_body_coverage].
      split.
      { intros HN m D sigma WD HE.
        apply andb_true_iff in HN as [HAnn Ht].
        pose proof (normal_read_identity _ _ _ _ HAnn HR) as EA; subst A.
        destruct (IH_domain_typing HAnn m D sigma WD HE) as [A' [V [EA [EV [[PA'] HAhead]]]]].
        change (Some (𝓤 a)=Some V) in EV; injection EV as EV; subst V.
        pose proof (replacement_normal _ _ _ _ _ _ HAnn (environment_normal _ _ _ _ HE) EA) as HA'.
        pose proof (lifted_environment _ _ _ _ _ _ _ _ _ HE PA HAnn EA PA') as EL.
        pose (WL := wf_extend D A' a PA' HA').
        destruct (IH_codomain_typing HNB _ _ _ WL EL) as [B' [V [EB [EV [[PB'] HBhead]]]]].
        change (Some (𝓤 b)=Some V) in EV; injection EV as EV; subst V.
        destruct (IH_body_typing Ht _ _ _ WL EL) as [t' [V [Et [EV [[Pt'] Hthead]]]]].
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
              (proj2 (quote_normal _ _ HA')) PA' PB' HB' Pt'). }
      { intros HN n D sigma mu WD E HE HS HC v V Q EV.
        apply andb_true_iff in HN as [HAnn Ht].
        assert (Ann=A) by (eapply normal_read_identity;eassumption);subst A.
        destruct (sorted_subcall r _ _ _ _ IH_domain_typing HAnn _ D sigma WD E) as [A' [EA [HA' [PA']]]].
        pose (EL:=lifted_environment _ _ _ _ _ _ _ _ _ E PA HAnn EA PA').
        pose (WL:=wf_extend D A' a PA' HA').
        pose (HEL:=transpose_erasure _ _ mu sigma HE).
        pose (HSL:=shifted_garbage _ _ _ _ _ _ mu A' a PA' E HE HS).
        pose (HCL:=lifted_images _ _ _ _ _ _ _ _ _ _ PA PA' HAnn HA' E EA HE HS HC).
        destruct (sorted_subcall r _ _ _ _ IH_codomain_typing HNB _ _ _ WL EL) as [B' [EB [HB' [PB']]]].
        destruct (IH_body_typing Ht _ _ _ WL EL) as [t' [T' [Et [ET [[Pt'] Hhead]]]]].
        rewrite EB in ET;injection ET as ET;subst T'.
        change (match replace_nf r Ann sigma,replace_nf r t (transpose sigma) with
          Some x,Some y=>Some (lam x y)|_,_=>None end=Some v) in EV.
        rewrite EA,Et in EV;injection EV as EV;subst v.
        pose (Out:=typ_lambda D A' t' A' B' (quote A') a b PA'
          (proj2 (quote_normal _ _ HA')) PA' PB' HB' Pt').
        rewrite (canonical_unique _ _ _ _ _ Q Out);unfold Out.
        change (covers (Keep (MLam (canonical PA') (canonical Pt')) (MPi (canonical PA') (canonical PB')))
          (memory_rounds (S r) (Keep (MLam (memory_replace mu (lean PAnn))
            (memory_replace (memory_transpose mu) (lean Pt)))
            (MPi (memory_replace mu (lean PA)) (memory_replace (memory_transpose mu) (lean PB)))))).
        rewrite rounds_keep,rounds_lam,rounds_pi;apply cover_keep.
        + apply cover_lam;[exact (IH_annotation_coverage HAnn _ _ _ _ WD E HE HS HC _ _ PA' EA)|
            exact (IH_body_coverage Ht _ _ _ _ WL EL HEL HSL HCL _ _ Pt' Et)].
        + apply cover_pi;[exact (IH_domain_coverage HAnn _ _ _ _ WD E HE HS HC _ _ PA' EA)|
            exact (IH_codomain_coverage HNB _ _ _ _ WL EL HEL HSL HCL _ _ PB' EB)]. }
      - intros k G f u A B C du UN a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC.
        destruct IHF as [IH_function_typing IH_function_coverage].
        destruct IHU as [IH_argument_typing IH_argument_coverage].
        destruct IHUN as [IH_normal_argument_typing IH_normal_argument_coverage].
        destruct IHA as [IH_domain_typing IH_domain_coverage].
        destruct IHB as [IH_codomain_typing IH_codomain_coverage].
        destruct IHC as [IH_result_typing IH_result_coverage].
        split.
      { intros HN m D sigma WD HE.
        change (normalb f && normalb u && negb (isLambda f)=true) in HN.
        repeat rewrite andb_true_iff in HN; destruct HN as [[Hf Hu] Hnf]; apply negb_true_iff in Hnf.
        pose proof (normal_read_identity _ _ _ _ Hu HR) as EU; subst UN.
        pose proof (type_normal _ _ _ _ PU) as HA.
        pose proof (type_normal _ _ _ _ PF) as HP; apply andb_true_iff in HP as [_ HB].
        destruct (IH_domain_typing HA m D sigma WD HE) as [A' [V [EA [EV [[PA'] HAhead]]]]].
        change (Some (𝓤 a)=Some V) in EV; injection EV as EV; subst V.
        pose proof (replacement_normal _ _ _ _ _ _ HA (environment_normal _ _ _ _ HE) EA) as HA'.
        pose proof (lifted_environment _ _ _ _ _ _ _ _ _ HE PA HA EA PA') as EL.
        pose (WL := wf_extend D A' a PA' HA').
        destruct (IH_codomain_typing HB _ _ _ WL EL) as [B' [V [EB [EV [[PB'] HBhead]]]]].
        change (Some (𝓤 b)=Some V) in EV; injection EV as EV; subst V.
        destruct (IH_function_typing Hf m D sigma WD HE) as [F [V [EF [EV [[PF'] HFhead]]]]].
        change (match replace_nf r A sigma,replace_nf r B (transpose sigma) with
          Some x,Some y=>Some (Π x y)|_,_=>None end=Some V) in EV.
        rewrite EA,EB in EV; injection EV as EV; subst V.
        destruct (IH_argument_typing Hu m D sigma WD HE) as [U [V [EU [EV [[PU'] HUhead]]]]].
        rewrite EA in EV; injection EV as EV; subst V.
        destruct (IH_result_typing HNC m D sigma WD HE) as [C' [V [EC' [EV [[PC'] HChead]]]]].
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
          destruct ((proj1 (Lower q (Nat.lt_succ_diag_r q) _ _ _ _ Pbody)) Hbody _ D _ WD ES)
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
              (proj2 (quote_normal _ _ HUN)) Ee). }
      { intros HN n D sigma mu WD E HE HS HC v V Q EV.
        change (normalb f && normalb u && negb (isLambda f)=true) in HN.
        repeat rewrite andb_true_iff in HN;destruct HN as [[Hf Hu] Hnf];apply negb_true_iff in Hnf.
        assert (u=UN) by (eapply normal_read_identity;eassumption);subst UN.
        pose proof (type_normal _ _ _ _ PU) as HA.
        pose proof (type_normal _ _ _ _ PF) as HP;apply andb_true_iff in HP as [_ HB].
        destruct (sorted_subcall r _ _ _ _ IH_domain_typing HA _ D sigma WD E) as [A' [EA [HA' [PA']]]].
        pose (EL:=lifted_environment _ _ _ _ _ _ _ _ _ E PA HA EA PA').
        pose (WL:=wf_extend D A' a PA' HA').
        pose (HEL:=transpose_erasure _ _ mu sigma HE).
        pose (HSL:=shifted_garbage _ _ _ _ _ _ mu A' a PA' E HE HS).
        pose (HCL:=lifted_images _ _ _ _ _ _ _ _ _ _ PA PA' HA HA' E EA HE HS HC).
        destruct (sorted_subcall r _ _ _ _ IH_codomain_typing HB _ _ _ WL EL) as [B' [EB [HB' [PB']]]].
        destruct (IH_function_typing Hf _ _ _ WD E) as [F [FT [EF [EFT [[PF'] HFhead]]]]].
        change (match replace_nf r A sigma,replace_nf r B (transpose sigma) with
          Some x,Some y=>Some (Π x y)|_,_=>None end=Some FT) in EFT.
        rewrite EA,EB in EFT;injection EFT as EFT;subst FT.
        destruct (IH_argument_typing Hu _ _ _ WD E) as [U [UT [EU [EUT [[PU'] HUhead]]]]].
        rewrite EA in EUT;injection EUT as EUT;subst UT.
        pose proof (replacement_normal _ _ _ _ _ _ Hf (environment_normal _ _ _ _ E) EF) as HFN.
        pose proof (replacement_normal _ _ _ _ _ _ Hu (environment_normal _ _ _ _ E) EU) as HUN.
        pose proof (IH_function_coverage Hf _ _ _ _ WD E HE HS HC _ _ PF' EF) as HCF.
        pose proof (IH_argument_coverage Hu _ _ _ _ WD E HE HS HC _ _ PU' EU) as HCU.
        assert (HCore:memory_normal (memory_rounds (S r)
          (MApp (memory_replace mu (lean PF)) (memory_replace mu (lean PU))))=true).
        { pose (P:=typ_application G f u A B C du u a b dc PF PU PUN PA PB PC HNC HR EC).
          assert (HN:normalb (app f u)=true) by (cbn [normalb];rewrite Hf,Hu,Hnf;reflexivity).
          pose proof (derived_normal r _ _ _ _ _ _ P mu HN WD
            (environment_ext _ _ _ _ _ _ _ HE E) HS) as HM.
          cbn [P lean memory_replace] in HM;repeat rewrite rounds_keep in HM.
          cbn [memory_normal] in HM;repeat rewrite andb_true_iff in HM;tauto. }
      change (match replace_nf r f sigma,replace_nf r u sigma with
        Some x,Some y=>apply_nf r _ x y|_,_=>None end=Some v) in EV.
      rewrite EF,EU in EV.
      destruct (isLambda F) eqn:HFL.
      + destruct (product_grade_bound _ _ _ _ _ _ _ (HFhead Hnf eq_refl) HA PA PB) as [Har Hbr].
        destruct r as [|q];[lia|].
        destruct F;try discriminate HFL.
        apply andb_true_iff in HFN as [HAnn Hbody].
        dependent elimination PF' as [typ_lambda D F1 F2 A' B' da' a' b' PAnn' ERAnn' PAN' PBN' HBN' Pbody].
        assert (F1=A') by (eapply normal_read_identity;eassumption);subst F1.
        pose (ES:=single_environment q _ D A' U a PA' HA' PU' HUN ltac:(lia)).
        pose (mus:=single_memory (canonical PU')).
        pose (HES:=single_erasure _ _ _ _ PU' HUN).
        pose (HSS:=single_garbage q _ _ _ _ PU' HUN).
        pose (HCS:=single_coverage q _ _ A' _ PU' HUN).
        change (subst_nf q 0 _ F2 U=Some v) in EV;rewrite subst_nf_replace in EV.
        assert (origin:covers (body_origin q Pbody PU') (memory_rounds (S(S q))
          (MApp (memory_replace mu (lean PF)) (memory_replace mu (lean PU))))).
        { eapply (beta_before_lower q _ D A' a U _ _ PA' PU' Pbody); [exact HAnn|exact HUN|exact Hbody|lia|exact HCF|exact HCU|exact HCore| |].
          - apply canonical_normal,HAnn.
          - change (memory_normal (canonical PAN') && memory_normal (canonical PBN')=true).
            apply andb_true_iff;split;[apply canonical_normal,HAnn|apply canonical_normal,HBN']. }
        pose proof ((proj2 (Lower q (Nat.lt_succ_diag_r q) _ _ _ _ Pbody)) Hbody _ D _ mus WD ES HES HSS HCS _ _ Q EV) as HCB.
        cbn [lean memory_replace];repeat rewrite rounds_keep.
        eapply cover_trans.
        * eapply cover_trans; [exact HCB|exact origin].
        * apply cover_pruned;repeat apply MemoryPruning.MemoryPruning.prune_drop;
            apply MemoryPruning.MemoryPruning.reflexive.
      + destruct (sorted_subcall r _ _ _ _ IH_result_typing HNC _ D sigma WD E) as [C' [EC' [HC' [PC']]]].
        destruct (naturality_exists r r r _ _ B u C dc sigma C' B' U HB Hu
          (environment_normal _ _ _ _ E) EC EC' EB EU) as [e [Ee Ebound]].
        rewrite (apply_neutral _ _ _ _ HFL) in EV;injection EV as EV;subst v.
        pose (Out:=typ_application D F U A' B' C' (quote U) U a b e PF' PU' PU' PA' PB' PC'
          HC' (proj2 (quote_normal _ _ HUN)) Ee).
        rewrite (canonical_unique _ _ _ _ _ Q Out);unfold Out.
        change (covers (Keep (Keep (memory_apply (canonical PF') (canonical PU')) (canonical PU'))
          (Keep (canonical PC') (MPi (canonical PA') (canonical PB'))))
          (memory_rounds (S r) (Keep (Keep (MApp (memory_replace mu (lean PF))
            (memory_replace mu (lean PU))) (memory_replace mu (lean PUN)))
            (Keep (memory_replace mu (lean PC)) (MPi (memory_replace mu (lean PA))
              (memory_replace (memory_transpose mu) (lean PB))))))).
        repeat rewrite rounds_keep;rewrite rounds_pi;apply cover_keep.
        * apply cover_keep.
          -- apply (application_result _ _ _ _ _ _ _ HCF HCU HCore);[apply apply_reduces|].
             apply normal_neutral_application;[apply canonical_normal,HFN|apply canonical_normal,HUN|].
             rewrite canonical_erasure by exact HFN;exact HFL.
          -- exact (IH_normal_argument_coverage Hu _ _ _ _ WD E HE HS HC _ _ PU' EU).
        * apply cover_keep;[exact (IH_result_coverage HNC _ _ _ _ WD E HE HS HC _ _ PC' EC')|].
          apply cover_pi;[exact (IH_domain_coverage HA _ _ _ _ WD E HE HS HC _ _ PA' EA)|
            exact (IH_codomain_coverage HB _ _ _ _ WL EL HEL HSL HCL _ _ PB' EB)]. }
  }
  exact (proj2 H).
Qed.

Theorem fused r : forall n (G:Ctx nat n) t T (P:typ G t T),joint r G t T P.
Proof. induction r using lt_wf_ind; apply joint_step,H. Qed.


Definition normalized_size r M K := tower (S r) (2*(M*K)+2).

(** The same size bound covers each generated premise field and scope. It
    depends on the starting lean memory and the input image sizes. *)
Theorem bounded_outputs r k n (G:Ctx nat k) (D:Ctx nat n) t T (P:typ G t T)
    sigma mu (WD:wf D) M K :
  normalb t=true -> Environment r G D sigma -> (forall i,erase (mu i)=sigma i) ->
  (forall i,GarbageSafe D (mu i) r) -> CoveredImages r G D sigma mu ->
  memory_nodes (lean P)<=M -> 1<=K -> (forall i,memory_nodes (mu i)<=K) ->
  exists v V (Q:typ D v V), replace_nf r t sigma=Some v /\ replace_nf r T sigma=Some V /\
    normalb v=true /\ typing_fields Q<=Nat.max (context_fields WD) (normalized_size r M K) /\
    NormalizedScopeFields.typing_scopes Q<=
      Nat.max (NormalizedScopeFields.context_scopes WD) (n+normalized_size r M K) /\
    (isLambda t=false -> isLambda v=true -> Classified r G T).
Proof.
  intros HN E HE HG HC HM HK HI.
  destruct (fused r _ _ _ _ P) as [HT cover].
  destruct (HT HN _ D sigma WD E) as [v [V [Ev [EV [[Q] head]]]]].
  pose proof (replacement_normal _ _ _ _ _ _ HN (environment_normal _ _ _ _ E) Ev) as HV.
  pose (N:=memory_rounds (S r) (memory_replace mu (lean P))).
  assert (HCQ : covers (canonical Q) N) by (apply cover with (D:=D) (sigma:=sigma); assumption).
  assert (SZ : memory_nodes N<=normalized_size r M K).
  { unfold N,normalized_size. eapply Nat.le_trans; [apply memory_rounds_nodes|].
    apply tower_monotone. pose proof (memory_replace_nodes _ (lean P) _ mu K HK HI); nia. }
  exists v,V,Q. split; [exact Ev|]. split; [exact EV|]. split; [exact HV|]. split.
  - apply (canonical_complete _ _ _ _ Q WD _ HV); [lia|].
    pose proof (field_bound _ _ _ HCQ); pose proof (fields_nodes _ N); lia.
  - split; [|exact head].
    eapply NormalizedReadbackScopes.covered_output; [exact HV|apply Nat.le_max_l|exact HCQ|].
    pose proof (MemoryScopeCoverage.scope_nodes _ N); lia.
Qed.

(** Inverting a structural function result recovers the actual input
    derivation for the lower-rank recursive call. This projection uses no
    successful substitution on the new body. *)
Lemma lambda_premise n (D:Ctx nat n) Ann body V (P:typ D (lam Ann body) V) :
  normalb (lam Ann body)=true ->
  exists B (PB:typ (D&Ann) body B),V=Π Ann B /\
    typing_fields PB<=typing_fields P /\
    NormalizedScopeFields.typing_scopes PB<=NormalizedScopeFields.typing_scopes P.
Proof.
  intro HN; apply andb_true_iff in HN as [HA _].
  dependent elimination P as [typ_lambda D Ann body A B da a b PAnn ER PA PB HB Pt].
  assert (Ann=A) by (eapply normal_read_identity;eassumption);subst A.
  exists B,Pt; split; [reflexivity|]. cbn [typing_fields NormalizedScopeFields.typing_scopes]; lia.
Qed.

Theorem generated_beta_origin r k n (G:Ctx nat k) (D:Ctx nat n) f T (P:typ G f T)
    sigma mu (WD:wf D) M K Ann body :
  normalb f=true -> Environment r G D sigma -> (forall i,erase (mu i)=sigma i) ->
  (forall i,GarbageSafe D (mu i) r) -> CoveredImages r G D sigma mu ->
  memory_nodes (lean P)<=M -> 1<=K -> (forall i,memory_nodes (mu i)<=K) ->
  replace_nf r f sigma=Some (lam Ann body) ->
  exists B (PB:typ (D&Ann) body B),replace_nf r T sigma=Some (Π Ann B) /\
    typing_fields PB<=Nat.max (context_fields WD) (normalized_size r M K) /\
    NormalizedScopeFields.typing_scopes PB<=
      Nat.max (NormalizedScopeFields.context_scopes WD) (n+normalized_size r M K).
Proof.
  intros HN E HE HG HC HM HK HI EF.
  destruct (bounded_outputs _ _ _ _ _ _ _ P _ _ WD M K HN E HE HG HC HM HK HI)
    as [F [V [Q [Ev [EV [HV [FV [SV head]]]]]]]].
  rewrite EF in Ev; injection Ev as <-.
  destruct (lambda_premise _ _ _ _ _ Q HV) as [B [PB [-> [FB SB]]]].
  exists B,PB;split; [exact EV|]; split; lia.
Qed.

End FusedHereditaryCoverage.
Print Assumptions FusedHereditaryCoverage.derived_normal.
Print Assumptions FusedHereditaryCoverage.lifted_images.
Print Assumptions FusedHereditaryCoverage.fused.
Print Assumptions FusedHereditaryCoverage.bounded_outputs.
Print Assumptions FusedHereditaryCoverage.generated_beta_origin.
Print Assumptions FusedHereditaryCoverage.beta_before_lower.
