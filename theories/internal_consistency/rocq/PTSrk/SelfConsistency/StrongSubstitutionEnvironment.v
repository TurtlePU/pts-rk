(** Constructed normal-context interface for admission of the ORIGINAL strong
    substitution worker. Its classifier bounds concern old declarations;
    no worker success or normalization of the new raw subject is assumed. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationScriptWorkers PositiveNormalizationReadbackWorkers
  NormalFormAlgebra NormalTypeEnvironments NormalizedTypeJudgments NormalizedTypeStructure
  NormalizedTypeRenaming NormalizedHereditarySubstitution RawTypeSubstitution.

Module StrongSubstitutionEnvironment.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
  NormalizationScriptWorkers.NormalizationScriptWorkers NormalFormAlgebra.NormalFormAlgebra
  NormalTypeEnvironments.NormalTypeEnvironments NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeStructure.NormalizedTypeStructure NormalizedTypeRenaming.NormalizedTypeRenaming
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  RawTypeSubstitution.RawTypeSubstitution.

Record StrongEnvironment r m n (G : Ctx nat (S m+n)) (D : Ctx nat (m+n))
  (u U : Term nat n) : Prop := {
  strong_normal_environment : Environment r G D (@push nat m n U);
  strong_raw_typed : forall i,exists T,
    replace_nf r (G !! i) (@push nat m n U)=Some T /\
    inhabited (typ D (@push nat m n u i) T);
  strong_selected : Classified r G (G !! division)
}.

Lemma raw_environment r m n G D u U du : StrongEnvironment r m n G D u U ->
  readN u du=Some U ->
  RawEnvironment r G D (@push nat m n u) (@push nat m n U) (single_scripts m n du).
Proof. intros [EN ET ES] ER; constructor; [exact EN|exact (single_reads m n u U du ER)|exact ET]. Qed.

Lemma single_environment r n (D : Ctx nat n) A u U du a :
  typ D A (𝓤 a) -> normalb A=true -> typ D u A -> typ D U A ->
  readN u du=Some U -> a<=r -> StrongEnvironment r 0 n (D & A) D u U.
Proof.
  intros PA HA PU PUN ER Har.
  destruct (single_raw_environment _ _ _ _ _ _ _ _ PA HA PU PUN ER Har) as [EN EE ET].
  constructor; [exact EN|exact ET|].
  exists a; split; [exact Har|constructor; exact (weakened _ _ _ _ PA _ _ PA HA)].
Qed.

Lemma lifted_environment r m n (G : Ctx nat (S m+n)) (D : Ctx nat (m+n)) u U du A a :
  StrongEnvironment r m n G D u U -> readN u du=Some U -> wf D ->
  typ G A (𝓤 a) -> normalb A=true ->
  exists A', inhabited (wf (D & A')) /\ StrongEnvironment r (S m) n (G & A) (D & A') u U.
Proof.
  intros E ER WD PA HA.
  pose proof (raw_environment _ _ _ _ _ _ _ _ E ER) as RE.
  pose proof (strong_normal_environment _ _ _ _ _ _ _ E) as EN.
  destruct (sorted_replacement r _ _ _ _ PA HA _ _ _ WD EN) as [A' [EA [HA' [PA']]]].
  pose proof (lifted_raw_environment _ _ _ _ _ _ _ _ _ _ _ RE PA HA EA PA') as EL.
  exists A'; split; [constructor; exact (wf_extend D A' a PA' HA')|].
  constructor.
  - exact (normalized_environment _ _ _ _ _ _ EL).
  - exact (raw_environment_typed _ _ _ _ _ _ EL).
  - destruct (strong_selected _ _ _ _ _ _ _ E) as [s [HS [PS]]].
    exists s; split; [exact HS|constructor; exact (weakened _ _ _ _ PS _ _ PA HA)].
Qed.

Theorem application_transport r m n (G : Ctx nat (S m+n)) (D : Ctx nat (m+n))
  u U du f x A B :
  StrongEnvironment r m n G D u U -> readN u du=Some U -> wf D ->
  typ G f (Π A B) -> typ G x A -> Classified r G (Π A B) ->
  exists A' B', inhabited (typ D (f ◁ᵢ u) (Π A' B')) /\
    inhabited (typ D (x ◁ᵢ u) A') /\ Classified r D (Π A' B').
Proof.
  intros E ER WD PF PX [s [HS [PS]]].
  pose proof (raw_environment _ _ _ _ _ _ _ _ E ER) as RE.
  pose proof (strong_normal_environment _ _ _ _ _ _ _ E) as EN.
  pose proof (type_normal _ _ _ _ PF) as HN.
  destruct (sorted_replacement r _ _ _ _ PS HN _ _ _ WD EN) as [V [EV [HV [PV]]]].
  change (match replace_nf r A (@push nat m n U),
    replace_nf r B (transpose (@push nat m n U)) with
    Some a,Some b=>Some (Π a b)|_,_=>None end=Some V) in EV.
  destruct (replace_nf r A (@push nat m n U)) as [A'|] eqn:EA; try discriminate EV.
  destruct (replace_nf r B (transpose (@push nat m n U))) as [B'|] eqn:EB; try discriminate EV.
  injection EV as EV; subst V.
  destruct (raw_substitution _ _ _ _ PF r _ _ _ _ _ WD RE) as [V [EV [PF']]].
  change (match replace_nf r A (@push nat m n U),
    replace_nf r B (transpose (@push nat m n U)) with
    Some a,Some b=>Some (Π a b)|_,_=>None end=Some V) in EV.
  rewrite EA,EB in EV; injection EV as EV; subst V.
  destruct (raw_substitution _ _ _ _ PX r _ _ _ _ _ WD RE) as [V [EV [PX']]].
  rewrite EA in EV; injection EV as EV; subst V.
  exists A',B'; split; [constructor; exact PF'|]; split; [constructor; exact PX'|].
  exists s; split; [exact HS|constructor; exact PV].
Qed.

End StrongSubstitutionEnvironment.
Print Assumptions StrongSubstitutionEnvironment.raw_environment.
Print Assumptions StrongSubstitutionEnvironment.single_environment.
Print Assumptions StrongSubstitutionEnvironment.lifted_environment.
Print Assumptions StrongSubstitutionEnvironment.application_transport.
