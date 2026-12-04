(** Constructors for source-facing packets. Conversion compares readbacks
    along a supplied counted source span; no normalization of a raw type is
    assumed. Product views construct their strong certificates from typing. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedTypeJudgments
  NormalizedTypeStructure NormalizedTypeReduction NormalizedSourcePackets
  CertificateParallelSpans ReadbackSpanCoherence.

Module NormalizedPacketOperations.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeReduction.NormalizedTypeReduction NormalizedSourcePackets.NormalizedSourcePackets
  CertificateParallelSpans.CertificateParallelSpans ReadbackSpanCoherence.ReadbackSpanCoherence.

Lemma retarget_packet n (D : Ctx nat n) t A B b k :
  TypePacket D t A -> typ D B (𝓤 b) -> span k A B -> inhabited (TypePacket D t B).
Proof.
  intros P PB E; destruct (typed_readback _ _ _ _ PB) as [BN [db [HC [HR [HN [PBN]]]]]].
  pose proof (coherent _ _ _ _ _ _ _ _ E (type_readback P) HR) as EN.
  constructor; refine {| normal_type:=BN; type_grade:=b; packet_typing:=_;
    raw_type_classifier:=PB; type_certificate:=db; type_checked:=HC; type_readback:=HR |}.
  rewrite <- EN; exact (packet_typing P).
Qed.

Definition product_packet n (D : Ctx nat n) A AN B da a b
  (PA : typ D A (𝓤 a)) (RA : readN A da=Some AN)
  (PB : typ (D & AN) B (𝓤 b)) : TypePacket D (Π A B) (𝓤 (Nat.max (S a) b)) :=
  {| normal_type:=𝓤 (Nat.max (S a) b); type_grade:=0;
     packet_typing:=typ_product D A B AN da a b PA RA PB;
     raw_type_classifier:=typ_sort D (Nat.max (S a) b) (context_of_typ PA);
     type_certificate:=NAtomic ASort; type_checked:=eq_refl; type_readback:=eq_refl |}.

Lemma lambda_packet n (D : Ctx nat n) A AN B t da a b :
  typ D A (𝓤 a) -> checkN A da=true -> readN A da=Some AN -> typ D AN (𝓤 a) ->
  typ (D & AN) B (𝓤 b) -> TypePacket (D & AN) t B ->
  inhabited (TypePacket D (lam A t) (Π A B)).
Proof.
  intros PA CA RA PAN PB P.
  destruct (readback_preserves _ _ _ _ _ _ PB (type_readback P)) as [PBN].
  pose proof (proj1 (proj1 readback_formed _ _ _ _ (type_readback P))) as HBN.
  constructor; refine {| normal_type:=Π AN (normal_type P); type_grade:=Nat.max (S a) b;
    packet_typing:=typ_lambda D A t AN (normal_type P) da a b PA RA PAN PBN HBN (packet_typing P);
    raw_type_classifier:=typ_product D A B AN da a b PA RA PB;
    type_certificate:=NAtomic (AProduct da (type_certificate P)) |}.
  - change (checkN A da && checkN B (type_certificate P)=true); rewrite CA,(type_checked P); reflexivity.
  - change (match readN A da,readN B (type_certificate P) with
      Some X,Some Y=>Some (Π X Y)|_,_=>None end=Some (Π AN (normal_type P))).
    rewrite RA,(type_readback P); reflexivity.
Qed.

Record ProductData {n} (D : Ctx nat n) f A B : Type := {
  domain_normal : Term nat n;
  codomain_normal : Term nat (S n);
  domain_grade : nat;
  codomain_grade : nat;
  domain_certificate : NCert;
  codomain_certificate : NCert;
  function_typing : typ D f (Π domain_normal codomain_normal);
  domain_raw_typing : typ D A (𝓤 domain_grade);
  domain_normal_typing : typ D domain_normal (𝓤 domain_grade);
  codomain_raw_typing : typ (D & domain_normal) B (𝓤 codomain_grade);
  codomain_normal_typing : typ (D & domain_normal) codomain_normal (𝓤 codomain_grade);
  domain_checked : checkN A domain_certificate=true;
  codomain_checked : checkN B codomain_certificate=true;
  domain_readback : readN A domain_certificate=Some domain_normal;
  codomain_readback : readN B codomain_certificate=Some codomain_normal
}.

Lemma product_view n (D : Ctx nat n) f A B : TypePacket D f (Π A B) ->
  inhabited (ProductData D f A B).
Proof.
  intro P; pose proof (raw_type_classifier P) as PP.
  remember (𝓤 (type_grade P)) as T eqn:ET in PP; clear ET.
  dependent elimination PP as [typ_product D A B AN da a b PA RA PB].
  destruct (typed_readback _ _ _ _ PA) as [AN' [da' [CA' [RA' [HNA' [PAN']]]]]].
  assert (EN : AN=AN') by (eapply (proj1 script_unique); [exact RA|exact RA']); subst AN'.
  destruct (typed_readback _ _ _ _ PB) as [BN [db [CB [RB [HNB [PBN]]]]]].
  assert (EP : readN (Π A B) (NAtomic (AProduct da' db))=Some (Π AN BN)).
  { change (match readN A da',readN B db with Some X,Some Y=>Some (Π X Y)|_,_=>None end=Some (Π AN BN)).
    now rewrite RA',RB. }
  assert (EN : normal_type P=Π AN BN) by (eapply (proj1 script_unique); [exact (type_readback P)|exact EP]).
  constructor; refine (@Build_ProductData _ D f A B AN BN a b da' db _ PA PAN' PB PBN CA' CB RA' RB).
  rewrite <- EN; exact (packet_typing P).
Qed.

End NormalizedPacketOperations.
Print Assumptions NormalizedPacketOperations.retarget_packet.
Print Assumptions NormalizedPacketOperations.product_packet.
Print Assumptions NormalizedPacketOperations.lambda_packet.
Print Assumptions NormalizedPacketOperations.product_view.
