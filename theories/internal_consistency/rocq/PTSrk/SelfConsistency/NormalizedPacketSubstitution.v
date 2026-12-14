(** Dependent source packets use the ORIGINAL strong substitution worker.
    Both sorting of the raw substituted type and typing at its computed
    normal form are constructed; neither is an admission premise. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationStratified PositiveNormalizationReadback PositiveNormalizationReadbackWorkers
  NormalizationReadbackScripts NormalFormAlgebra NormalizedTypeJudgments
  NormalizedTypeStructure NormalizedTypeReduction RawTypeSubstitution
  StrongSubstitutionEnvironment NormalizedStrongAdmission NormalizedSourcePackets
  NormalizedPacketOperations.

Module NormalizedPacketSubstitution.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers
  NormalizationReadbackScripts.NormalizationReadbackScripts NormalFormAlgebra.NormalFormAlgebra
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction RawTypeSubstitution.RawTypeSubstitution
  StrongSubstitutionEnvironment.StrongSubstitutionEnvironment
  NormalizedStrongAdmission.NormalizedStrongAdmission NormalizedSourcePackets.NormalizedSourcePackets
  NormalizedPacketOperations.NormalizedPacketOperations.

Lemma substituted_type r n (D : Ctx nat n) A u U du T N dt a b :
  typ D A (𝓤 a) -> normalb A=true -> typ D u A -> typ D U A ->
  checkN u du=true -> readN u du=Some U -> a<=r ->
  typ (D & A) T (𝓤 b) -> checkN T dt=true -> readN T dt=Some N ->
  exists C dc, substitute_at r 0 n dt T u du=Some dc /\
    checkN (subst T u) dc=true /\ readN (subst T u) dc=Some C /\
    subst_nf r 0 n N U=Some C /\
    inhabited (typ D (subst T u) (𝓤 b)) /\ inhabited (typ D C (𝓤 b)).
Proof.
  intros PA HA PU PUN CU RU Har PT CT RT.
  pose proof (single_environment r n D A u U du a PA HA PU PUN RU Har) as E.
  destruct (substitute_at_succeeds r dt 0 n T (D & A) D (𝓤 b) u U du
    (context_of_typ PU) E PT RU CT CU) as [dc [ED CD]].
  destruct (substitute_at_reads r dt 0 n T u du dc N U CT CU RT RU ED) as [C [RC EC]].
  destruct (single_raw_typed r n D A u U du T (𝓤 b) a PA HA PU PUN RU Har PT)
    as [V [EV [PV]]].
  rewrite subst_nf_replace in EV; change (Some (𝓤 b)=Some V) in EV; injection EV as EV; subst V.
  exists C,dc; split; [exact ED|]; split; [exact CD|]; split; [exact RC|].
  split; [exact EC|]; split; [constructor; exact PV|].
  exact (readback_preserves _ _ _ _ _ _ PV RC).
Qed.

Lemma substitute_packet r n (D : Ctx nat n) A u U du t T a :
  typ D A (𝓤 a) -> normalb A=true -> typ D u A -> typ D U A ->
  checkN u du=true -> readN u du=Some U -> a<=r -> TypePacket (D & A) t T ->
  inhabited (TypePacket D (subst t u) (subst T u)).
Proof.
  intros PA HA PU PUN CU RU Har P.
  destruct (substituted_type r n D A u U du T (normal_type P) (type_certificate P) a (type_grade P)
    PA HA PU PUN CU RU Har (raw_type_classifier P) (type_checked P) (type_readback P))
    as [C [dc [ED [CD [RC [EC [[PT'] [PC]]]]]]]].
  destruct (single_raw_typed r n D A u U du t (normal_type P) a PA HA PU PUN RU Har (packet_typing P))
    as [V [EV [PV]]].
  rewrite EC in EV; injection EV as EV; subst V.
  constructor; exact {| normal_type:=C; type_grade:=type_grade P; packet_typing:=PV;
    raw_type_classifier:=PT'; type_certificate:=dc; type_checked:=CD; type_readback:=RC |}.
Qed.

Lemma single_readback r n (N : Term nat (S n)) U C :
  normalb N=true -> normalb U=true -> subst_nf r 0 n N U=Some C ->
  readN (subst N U) (replacement_script r N (@push nat 0 n U))=Some C.
Proof.
  intros HN HU E; rewrite subst_nf_replace in E.
  apply replacement_readback; [exact HN| |exact E].
  intro i; dependent elimination i as [fzero|fsucc i]; [exact HU|reflexivity].
Qed.

Lemma application_packet n (D : Ctx nat n) f u A B :
  TypePacket D f (Π A B) -> TypePacket D u A -> inhabited (TypePacket D (app f u) (subst B u)).
Proof.
  intros PF PU; destruct (product_view _ _ _ _ _ PF) as [V].
  destruct V as [AN BN a b da db PFN PA PAN PB PBN CA CB RA RB].
  assert (EN : normal_type PU=AN) by (eapply (proj1 script_unique); [exact (type_readback PU)|exact RA]).
  pose proof (packet_typing PU) as PUN; rewrite EN in PUN.
  destruct (typed_readback _ _ _ _ PUN) as [U [du [CU [RU [HU [PUU]]]]]].
  pose proof (proj1 (proj1 readback_formed _ _ _ _ RA)) as HA.
  pose proof (proj1 (proj1 readback_formed _ _ _ _ RB)) as HB.
  destruct (substituted_type a n D AN u U du B BN db a b PAN HA PUN PUU CU RU (Nat.le_refl a) PB CB RB)
    as [C [dc [ED [CD [RC [EC [[PCraw] [PC]]]]]]]].
  pose proof (proj1 (proj1 readback_formed _ _ _ _ RC)) as HC.
  pose proof (single_readback a n BN U C HB HU EC) as RCN.
  constructor; exact {| normal_type:=C; type_grade:=b;
    packet_typing:=typ_application D f u AN BN C du U a b
      (replacement_script a BN (@push nat 0 n U)) PFN PUN PUU PAN PBN PC HC RU RCN;
    raw_type_classifier:=PCraw; type_certificate:=dc; type_checked:=CD; type_readback:=RC |}.
Qed.

End NormalizedPacketSubstitution.
Print Assumptions NormalizedPacketSubstitution.substituted_type.
Print Assumptions NormalizedPacketSubstitution.substitute_packet.
Print Assumptions NormalizedPacketSubstitution.single_readback.
Print Assumptions NormalizedPacketSubstitution.application_packet.
