(** Quantitative packet interfaces use the original certificate's literal
    grades. Bounds are independent of expanded proof depth and field sizes. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadback NormalizationReadbackScripts NormalFormAlgebra
  NormalizedTypeJudgments NormalizedTypeStructure NormalizedTypeReduction NormalizedSyntaxBounds
  NormalizedSourcePackets NormalizedPacketOperations RawTypeSubstitution
  NormalizedOperationalRanks NormalizedRedexAllowance NormalizedMemorySafety NormalizedMemoryFields
  NormalizedEnvironmentAllowance.
Module NormalizedPacketAllowance.
Import PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction NormalizedSyntaxBounds.NormalizedSyntaxBounds
  NormalizedSourcePackets.NormalizedSourcePackets NormalizedPacketOperations.NormalizedPacketOperations
  RawTypeSubstitution.RawTypeSubstitution NormalizedOperationalRanks.NormalizedOperationalRanks
  NormalizedRedexAllowance.NormalizedRedexAllowance NormalizedMemorySafety.NormalizedMemorySafety
  NormalizedMemoryFields.NormalizedMemoryFields NormalizedEnvironmentAllowance.NormalizedEnvironmentAllowance.

Definition PacketLimit R {n D t A} (Q : @TypePacket n D t A) :=
  type_grade Q<=R /\ allowance (packet_typing Q)<=R /\ allowance (raw_type_classifier Q)<=R.
Definition ContextLimit R {n} (G D : Ctx nat n) :=
  ContextGrades D R /\ forall i,TermBound D (G !! i) R.

Lemma normal_classifier n (D : Ctx nat n) t A (Q : TypePacket D t A) :
  inhabited (typ D (normal_type Q) (𝓤 (type_grade Q))).
Proof. exact (readback_preserves _ _ _ _ _ _ (raw_type_classifier Q) (type_readback Q)). Qed.

Lemma packet_rank n (D : Ctx nat n) t A (Q : TypePacket D t A) : TypeRank D t (type_grade Q).
Proof. exists (normal_type Q);split;[constructor;exact (packet_typing Q)|apply normal_classifier]. Qed.

Lemma limits_from_typing n (D : Ctx nat n) t A T a R (Q : TypePacket D t A)
  (PT : typ D t T) (PA : typ D A (𝓤 a)) :
  allowance PT<=R -> a<=R -> allowance PA<=R -> PacketLimit R Q.
Proof.
  intros HT Ha HA;unfold PacketLimit.
  pose proof (grade_unique _ _ _ _ _ (raw_type_classifier Q) PA).
  pose proof (allowance_unique _ _ _ _ PT _ (packet_typing Q)).
  pose proof (allowance_unique _ _ _ _ PA _ (raw_type_classifier Q));lia.
Qed.

Lemma sorted_allowance n (D : Ctx nat n) t a (Q : TypePacket D t (𝓤 a)) :
  allowance (packet_sorted _ _ _ _ Q)=allowance (packet_typing Q).
Proof. apply allowance_unique. Qed.

Lemma context_empty_limit R : ContextLimit R ε ε.
Proof. split;intros i;dependent elimination i. Qed.

Lemma context_extend_limit n (G D : Ctx nat n) Ann A a R
  (PAnn : typ D Ann (𝓤 a)) (PA : typ D A (𝓤 a)) :
  ContextLimit R G D -> normalb A=true -> a<=R -> allowance PAnn<=R ->
  ContextLimit R (G & Ann) (D & A).
Proof.
  intros [HG HI] HN Ha HP;split.
  - apply context_grades_extend with (a:=a);assumption.
  - intro i;dependent elimination i as [fzero|fsucc i];cbn [index];unfold shift.
    all:eapply bound_renaming;[exact (wf_extend D A a PA HN)|intro j;reflexivity|].
    + exists (𝓤 a),PAnn;exact HP.
    + apply HI.
Qed.

Lemma sort_limits n (D : Ctx nat n) i R (W : wf D) (Q : TypePacket D (𝓤 i) (𝓤 0)) :
  PacketLimit R Q.
Proof.
  apply (limits_from_typing _ _ _ _ _ _ _ Q (typ_sort D i W) (typ_sort D 0 W));cbn [allowance];lia.
Qed.

Lemma variable_limits n (G D : Ctx nat n) i R (H : ContextData G D)
  (Q : TypePacket D (var i) (G !! i)) : ContextLimit R G D -> PacketLimit R Q.
Proof.
  intros [HG HI];destruct (HG i) as [a [Ha [PA]]].
  assert (HV : TypeRank D (var i) a).
  { exists (D !! i);split;constructor;[exact (typ_variable D i (context_wf _ _ _ H))|exact PA]. }
  pose proof (rank_unique _ _ _ _ _ (packet_rank _ _ _ _ Q) HV) as E.
  split;[lia|split].
  - rewrite (normal_zero _ _ _ _ (packet_typing Q) eq_refl);lia.
  - exact (bound_any _ _ _ _ _ (raw_type_classifier Q) (HI i)).
Qed.

Lemma product_limits n (D : Ctx nat n) Ann B A da a b R
  (PA : typ D Ann (𝓤 a)) (PB : typ (D & A) B (𝓤 b))
  (HR : readN Ann da=Some A) (Q : TypePacket D (Π Ann B) (𝓤 (Nat.max (S a) b))) :
  allowance PA<=R -> allowance PB<=R -> PacketLimit R Q.
Proof.
  intros HA HB;apply (limits_from_typing _ _ _ _ _ _ _ Q
    (typ_product D Ann B A da a b PA HR PB)
    (typ_sort D (Nat.max (S a) b) (context_of_typ PA)));cbn [allowance];lia.
Qed.

Lemma lambda_limits n (D : Ctx nat n) Ann body A B da a R
  (PAnn : typ D Ann (𝓤 a)) (PA : typ D A (𝓤 a)) (HR : readN Ann da=Some A)
  (P : TypePacket (D & A) body B) (Q : TypePacket D (lam Ann body) (Π Ann B)) :
  allowance PAnn<=R -> S a<=R -> PacketLimit R P -> PacketLimit R Q.
Proof.
  intros HAnn Ha [Hb [Ht HB]].
  destruct (normal_classifier _ _ _ _ P) as [PBN].
  pose proof (proj1 (proj1 readback_formed _ _ _ _ (type_readback P))) as HN.
  apply (limits_from_typing _ _ _ _ _ _ _ Q
    (typ_lambda D Ann body A (normal_type P) da a (type_grade P) PAnn HR PA PBN HN (packet_typing P))
    (typ_product D Ann B A da a (type_grade P) PAnn HR (raw_type_classifier P))).
  - cbn [allowance];lia.
  - lia.
  - cbn [allowance];lia.
Qed.

Lemma conversion_limits n (D : Ctx nat n) t A B b R
  (P : TypePacket D t A) (PB : typ D B (𝓤 b)) (Q : TypePacket D t B) :
  PacketLimit R P -> b<=R -> allowance PB<=R -> PacketLimit R Q.
Proof.
  intros [Ha [Ht HA]] Hb HB;exact (limits_from_typing _ _ _ _ _ _ _ Q (packet_typing P) PB Ht Hb HB).
Qed.

Lemma application_limits n (D : Ctx nat n) f u A B R
  (PF : TypePacket D f (Π A B)) (PU : TypePacket D u A)
  (Q : TypePacket D (app f u) (subst B u)) :
  PacketLimit R PF -> PacketLimit R PU -> PacketLimit R Q.
Proof.
  intros [Hg [Hf Hft]] [HgU [Hu Hut]].
  destruct (product_view _ _ _ _ _ PF) as [[AN BN a b da db PFN PA PAN PB PBN CA CB RA RB]].
  pose (PP:=typ_product D A B AN da a b PA RA PB).
  pose proof (grade_unique _ _ _ _ _ (raw_type_classifier PF) PP) as EG.
  assert (Ha : a<=R) by lia;assert (Hb : b<=R) by lia.
  assert (HPB : allowance PB<=R).
  { pose proof (allowance_unique _ _ _ _ (raw_type_classifier PF) _ PP);cbn [PP allowance] in *;lia. }
  assert (EN : normal_type PU=AN) by (eapply (proj1 script_unique);[exact (type_readback PU)|exact RA]).
  pose proof (packet_typing PU) as PUraw;rewrite EN in PUraw.
  destruct (typed_readback _ _ _ _ PUraw) as [U [du [CU [RU [HNU [PUN]]]]]].
  pose proof (proj1 (proj1 readback_formed _ _ _ _ RA)) as HNA.
  pose proof (single_raw_environment a _ _ _ _ _ _ _ PAN HNA PUraw PUN RU (Nat.le_refl a)) as EE.
  assert (HI : forall i,TermBound D (@push nat 0 n u i) R).
  { intro i;dependent elimination i as [fzero|fsucc i];cbn [push fin_match].
    - exists (normal_type PU),(packet_typing PU);exact Hu.
    - exists (D !! i),(typ_variable D i (context_of_typ PUraw));cbn [allowance];lia. }
  pose proof (raw_bound a R _ _ _ _ _ _ _ _ _ PB (context_of_typ PUraw) EE Ha HPB HI) as HBraw.
  destruct (single_raw_typed a _ _ _ _ _ _ _ _ _ PAN HNA PUraw PUN RU (Nat.le_refl a) PB)
    as [V [EV [PCraw]]].
  rewrite NormalFormAlgebra.NormalFormAlgebra.subst_nf_replace in EV.
  change (Some (𝓤 b)=Some V) in EV;injection EV as <-.
  assert (EQ : type_grade Q=b) by (eapply grade_unique;[exact (raw_type_classifier Q)|exact PCraw]).
  split;[lia|split;[|exact (bound_any _ _ _ _ _ (raw_type_classifier Q) HBraw)]].
  pose proof (packet_typing Q) as PT.
  dependent elimination PT as [typ_application D f u A2 B2 C2 du2 U2 a2 b2 dc2 PF2 PU2 PUN2 PA2 PB2 PC2 HNC2 HR2 HE2].
  pose proof (rank_unique _ _ _ _ _ (packet_rank _ _ _ _ PF)
    (function_rank _ _ _ _ _ _ _ PF2 PA2 PB2)) as ER.
  pose proof (allowance_unique _ _ _ _ (packet_typing PF) _ PF2) as EF.
  pose proof (allowance_unique _ _ _ _ (packet_typing PU) _ PU2) as EU.
  pose proof (allowance_unique _ _ _ _ (packet_typing Q) _
    (typ_application D f u A2 B2 (normal_type Q) du2 U2 a2 b2 dc2 PF2 PU2 PUN2 PA2 PB2 PC2 HNC2 HR2 HE2)) as ET.
  cbn [allowance] in ET;destruct (isLambda f);lia.
Qed.

End NormalizedPacketAllowance.
Print Assumptions NormalizedPacketAllowance.normal_classifier.
Print Assumptions NormalizedPacketAllowance.limits_from_typing.
Print Assumptions NormalizedPacketAllowance.context_extend_limit.
Print Assumptions NormalizedPacketAllowance.variable_limits.
Print Assumptions NormalizedPacketAllowance.lambda_limits.
Print Assumptions NormalizedPacketAllowance.application_limits.
