(** Raw-subject substitution in auxiliary normal-type data. Normalized
    images and raw images have actual typing witnesses and explicit readbacks.
    No strong-normalization admission or original subject reduction is used. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizationScriptWorkers
  NormalFormAlgebra NormalTypeSubstitutionReadback NormalizedTypeJudgments
  NormalizedTypeStructure NormalizedTypeRenaming NormalTypeEnvironments
  NormalizedHereditarySubstitution.

Module RawTypeSubstitution.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizationScriptWorkers.NormalizationScriptWorkers NormalFormAlgebra.NormalFormAlgebra
  NormalTypeSubstitutionReadback.NormalTypeSubstitutionReadback
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeRenaming.NormalizedTypeRenaming
  NormalTypeEnvironments.NormalTypeEnvironments
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution.

Record RawEnvironment r {k n} (G : Ctx nat k) (D : Ctx nat n)
  (sigma tau : Fin k -> Term nat n) (ds : Fin k -> NCert) : Prop := {
  normalized_environment : Environment r G D tau;
  raw_environment_reads : EnvironmentReads sigma tau ds;
  raw_environment_typed : forall i,exists T,
    replace_nf r (G !! i) tau=Some T /\ inhabited (typ D (sigma i) T)
}.

Lemma lifted_raw_environment r k n (G : Ctx nat k) (D : Ctx nat n) sigma tau ds A A' a :
  RawEnvironment r G D sigma tau ds -> typ G A (𝓤 a) -> normalb A=true ->
  replace_nf r A tau=Some A' -> typ D A' (𝓤 a) ->
  RawEnvironment r (G & A) (D & A') (transpose sigma) (transpose tau) (lift_scripts ds).
Proof.
  intros [EN ER ET] PA HA EA PA'.
  pose proof (replacement_normal _ _ _ _ _ _ HA (environment_normal _ _ _ _ EN) EA) as HA'.
  constructor.
  - exact (lifted_environment _ _ _ _ _ _ _ _ _ EN PA HA EA PA').
  - apply lifted_reads; exact ER.
  - intro i; dependent elimination i as [fzero|fsucc i].
    + exists (shift A'); split.
      * change (replace_nf r (shift A) (transpose tau)=Some (shift A')).
        rewrite replace_shift_lift,EA; reflexivity.
      * constructor; exact (typ_variable (D & A') fzero (wf_extend D A' a PA' HA')).
    + destruct (ET i) as [T [EQ [PT]]]; exists (shift T); split.
      * change (replace_nf r (shift (G !! i)) (transpose tau)=Some (shift T)).
        rewrite replace_shift_lift,EQ; reflexivity.
      * constructor; exact (weakened _ _ _ _ PT _ _ PA' HA').
Qed.

Lemma single_raw_environment r n (D : Ctx nat n) A u U du a :
  typ D A (𝓤 a) -> normalb A=true -> typ D u A -> typ D U A ->
  readN u du=Some U -> a<=r ->
  RawEnvironment r (D & A) D (@push nat 0 n u) (@push nat 0 n U) (single_scripts 0 n du).
Proof.
  intros PA HA PU PUN ER Har.
  pose proof (proj1 (proj1 readback_formed _ _ _ _ ER)) as HUN; constructor.
  - exact (single_environment _ _ _ _ _ _ PA HA PUN HUN Har).
  - exact (single_reads 0 n u U du ER).
  - intro i; dependent elimination i as [fzero|fsucc i].
    + exists A; split; [apply replace_shift_single,HA|constructor; exact PU].
    + exists (D !! i); split.
      * apply replace_shift_single; exact (proj1 (proj2 judgment_normality _ _ _ _ PU) i).
      * constructor; exact (typ_variable D i (context_of_typ PU)).
Qed.

Definition transported_script r {k n} d (t : Term nat k) (sigma : Fin k -> Term nat n) ds :=
  script_value (snd (script_workers r) k n d t sigma ds).

Lemma transported_readback r k n d (t T : Term nat k) (sigma tau : Fin k -> Term nat n) ds V :
  readN t d=Some T -> EnvironmentReads sigma tau ds -> replace_nf r T tau=Some V ->
  readN (replace sigma t) (transported_script r d t sigma ds)=Some V.
Proof. apply replacement_value. Qed.

Definition RawSpec {n} (G : Ctx nat n) t T : Prop :=
  forall r m (D : Ctx nat m) sigma tau ds,
  wf D -> RawEnvironment r G D sigma tau ds ->
  exists V, replace_nf r T tau=Some V /\ inhabited (typ D (replace sigma t) V).

Theorem raw_substitution : forall n (G : Ctx nat n) t T, typ G t T -> RawSpec G t T.
Proof.
  assert (H : (forall n (G : Ctx nat n), wf G -> True) /\
    (forall n (G : Ctx nat n) t T, typ G t T -> RawSpec G t T)).
  { apply judgment_induction.
    - exact I.
    - intros; exact I.
    - intros n G i W IW r m D sigma tau ds WD E.
      exists (𝓤 0); split; [reflexivity|constructor; exact (typ_sort D i WD)].
    - intros n G i W IW r m D sigma tau ds WD E.
      exact (raw_environment_typed _ _ _ _ _ _ E i).
    - intros n G Ann B A da a b PAnn IHAnn HR PB IHB r m D sigma tau ds WD E.
      pose proof (normalized_environment _ _ _ _ _ _ E) as EN.
      pose proof (raw_environment_reads _ _ _ _ _ _ E) as ER.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
      destruct (body_domain _ _ _ _ _ PB) as [aN PN].
      destruct (sorted_replacement r _ _ _ _ PN HA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
      pose proof (lifted_raw_environment _ _ _ _ _ _ _ _ _ _ _ E PN HA EA PA') as EL.
      pose (WL := wf_extend D A' aN PA' HA').
      destruct (IHAnn r _ _ _ _ _ WD E) as [V [EV [PAnn']]].
      change (Some (𝓤 a)=Some V) in EV; injection EV as EV; subst V.
      destruct (IHB r _ _ _ _ _ WL EL) as [V [EV [PB']]].
      change (Some (𝓤 b)=Some V) in EV; injection EV as EV; subst V.
      exists (𝓤 (Nat.max (S a) b)); split; [reflexivity|].
      constructor; exact (typ_product D (replace sigma Ann) (replace (transpose sigma) B) A'
        (transported_script r da Ann sigma ds) a b PAnn'
        (transported_readback _ _ _ _ _ _ _ _ _ _ HR ER EA) PB').
    - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB PT IHT
        r m D sigma tau ds WD E.
      pose proof (normalized_environment _ _ _ _ _ _ E) as EN.
      pose proof (raw_environment_reads _ _ _ _ _ _ E) as ER.
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HA.
      destruct (sorted_replacement r _ _ _ _ PA HA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
      pose proof (lifted_raw_environment _ _ _ _ _ _ _ _ _ _ _ E PA HA EA PA') as EL.
      pose proof (normalized_environment _ _ _ _ _ _ EL) as ELN.
      pose (WL := wf_extend D A' a PA' HA').
      destruct (sorted_replacement r _ _ _ _ PB HNB _ _ _ WL ELN) as [B' [EB [HB' [PB']]]].
      destruct (IHAnn r _ _ _ _ _ WD E) as [V [EV [PAnn']]].
      change (Some (𝓤 a)=Some V) in EV; injection EV as EV; subst V.
      destruct (IHT r _ _ _ _ _ WL EL) as [V [EV [Pt']]].
      rewrite EB in EV; injection EV as EV; subst V.
      exists (Π A' B'); split.
      + change (match replace_nf r A tau,replace_nf r B (transpose tau) with
          Some x,Some y=>Some (Π x y)|_,_=>None end=Some (Π A' B')).
        now rewrite EA,EB.
      + constructor; exact (typ_lambda D (replace sigma Ann) (replace (transpose sigma) t) A' B'
          (transported_script r da Ann sigma ds) a b PAnn'
          (transported_readback _ _ _ _ _ _ _ _ _ _ HR ER EA) PA' PB' HB' Pt').
    - intros n G f u A B C du U a b dc PF IHF PU IHU PUN IHUN PA IHA PB IHB PC IHC HNC HR EC
        r m D sigma tau ds WD E.
      pose proof (normalized_environment _ _ _ _ _ _ E) as EN.
      pose proof (raw_environment_reads _ _ _ _ _ _ E) as ER.
      pose proof (type_normal _ _ _ _ PU) as HA.
      pose proof (type_normal _ _ _ _ PF) as HP; apply andb_true_iff in HP as [_ HB].
      pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HU.
      destruct (sorted_replacement r _ _ _ _ PA HA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
      pose proof (lifted_environment _ _ _ _ _ _ _ _ _ EN PA HA EA PA') as EL.
      pose (WL := wf_extend D A' a PA' HA').
      destruct (sorted_replacement r _ _ _ _ PB HB _ _ _ WL EL) as [B' [EB [HB' [PB']]]].
      destruct (sorted_replacement r _ _ _ _ PC HNC _ _ _ WD EN) as [C' [EC' [HC' [PC']]]].
      destruct (hereditary r _ _ _ _ PUN HU _ _ _ WD EN) as [U' [V [EU [EV [[PUN'] HH]]]]].
      rewrite EA in EV; injection EV as EV; subst V.
      destruct (IHF r _ _ _ _ _ WD E) as [V [EV [PF']]].
      change (match replace_nf r A tau,replace_nf r B (transpose tau) with
        Some x,Some y=>Some (Π x y)|_,_=>None end=Some V) in EV.
      rewrite EA,EB in EV; injection EV as EV; subst V.
      destruct (IHU r _ _ _ _ _ WD E) as [V [EV [PU']]].
      rewrite EA in EV; injection EV as EV; subst V.
      destruct (naturality_exists r r r _ _ B U C dc tau C' B' U' HB HU
        (environment_normal _ _ _ _ EN) EC EC' EB EU) as [e [Ee Ebound]].
      exists C'; split; [exact EC'|].
      constructor; exact (typ_application D (replace sigma f) (replace sigma u) A' B' C'
        (transported_script r du u sigma ds) U' a b e PF' PU' PUN' PA' PB' PC' HC'
        (transported_readback _ _ _ _ _ _ _ _ _ _ HR ER EU) Ee).
  }
  exact (proj2 H).
Qed.

Corollary single_raw_typed r n (D : Ctx nat n) A u U du t T a :
  typ D A (𝓤 a) -> normalb A=true -> typ D u A -> typ D U A ->
  readN u du=Some U -> a<=r -> typ (D & A) t T ->
  exists V, subst_nf r 0 n T U=Some V /\ inhabited (typ D (subst t u) V).
Proof.
  intros PA HA PU PUN ER Har PT.
  pose proof (single_raw_environment _ _ _ _ _ _ _ _ PA HA PU PUN ER Har) as E.
  destruct (raw_substitution _ _ _ _ PT r _ _ _ _ _ (context_of_typ PU) E) as [V [EV PV]].
  exists V; rewrite subst_nf_replace; auto.
Qed.

End RawTypeSubstitution.
Print Assumptions RawTypeSubstitution.lifted_raw_environment.
Print Assumptions RawTypeSubstitution.single_raw_environment.
Print Assumptions RawTypeSubstitution.transported_readback.
Print Assumptions RawTypeSubstitution.raw_substitution.
Print Assumptions RawTypeSubstitution.single_raw_typed.
