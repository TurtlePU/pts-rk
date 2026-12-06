(** Source-facing finite packets. A typing packet retains sorting of the RAW
    original type and an ORIGINAL strong certificate for its normal readback.
    Context data retain both raw and normal declaration classifiers. No source
    coverage is postulated by these data definitions. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalizedTypeJudgments
  NormalizedTypeStructure NormalizedTypeRenaming NormalizedHereditarySubstitution
  NormalizedTypeReduction NormalizedStrongAdmission.

Module NormalizedSourcePackets.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments NormalizedTypeStructure.NormalizedTypeStructure
  NormalizedTypeRenaming.NormalizedTypeRenaming
  NormalizedHereditarySubstitution.NormalizedHereditarySubstitution
  NormalizedTypeReduction.NormalizedTypeReduction NormalizedStrongAdmission.NormalizedStrongAdmission.

Record TypePacket {n} (D : Ctx nat n) t A : Type := {
  normal_type : Term nat n;
  type_grade : nat;
  packet_typing : typ D t normal_type;
  raw_type_classifier : typ D A (𝓤 type_grade);
  type_certificate : NCert;
  type_checked : checkN A type_certificate=true;
  type_readback : readN A type_certificate=Some normal_type
}.
Arguments normal_type {n D t A} _.
Arguments type_grade {n D t A} _.
Arguments packet_typing {n D t A} _.
Arguments raw_type_classifier {n D t A} _.
Arguments type_certificate {n D t A} _.
Arguments type_checked {n D t A} _.
Arguments type_readback {n D t A} _.

Definition packet_sorted n (D : Ctx nat n) t a (P : TypePacket D t (𝓤 a)) : typ D t (𝓤 a).
Proof.
  destruct P as [N b PT PA d HC HR].
  pose proof (normal_read_identity n (𝓤 a) N d eq_refl HR) as EN; subst N; exact PT.
Defined.

Lemma typed_readback n (D : Ctx nat n) t T : typ D t T ->
  exists v d, checkN t d=true /\ readN t d=Some v /\ normalb v=true /\ inhabited (typ D v T).
Proof.
  intro P; destruct (auxiliary_admission _ _ _ _ P) as [d HD].
  destruct (proj1 readback_accepted _ _ _ HD) as [v [EV [HV Hrest]]].
  exists v,d; split; [exact HD|]; split; [exact EV|]; split; [exact HV|].
  exact (readback_preserves _ _ _ _ _ _ P EV).
Qed.

Lemma packet_normalized n (D : Ctx nat n) t A (P : TypePacket D t A) :
  exists v d, checkN t d=true /\ readN t d=Some v /\ normalb v=true /\
    inhabited (typ D v (normal_type P)).
Proof. apply typed_readback,packet_typing. Qed.

Inductive ContextData : forall {n}, Ctx nat n -> Ctx nat n -> Type :=
| context_empty : ContextData ε ε
| context_extend {n} (G D : Ctx nat n) A A' a d :
    ContextData G D -> typ D A (𝓤 a) -> checkN A d=true -> readN A d=Some A' ->
    typ D A' (𝓤 a) -> ContextData (G & A) (D & A').

Definition context_wf n (G D : Ctx nat n) (H : ContextData G D) : wf D.
Proof.
  destruct H as [|n G D A A' a d H PA HC HR PAN].
  - exact wf_empty.
  - exact (wf_extend D A' a PAN (proj1 (proj1 readback_formed _ _ _ _ HR))).
Defined.

Lemma context_unique n (G D : Ctx nat n) (H : ContextData G D) :
  forall E,ContextData G E -> D=E.
Proof.
  induction H as [|n G D A A' a d H IH PA HC HR PAN]; intros E Q.
  - dependent elimination Q; reflexivity.
  - dependent elimination Q as [context_extend G D2 A A2 a2 d2 H2 PA2 HC2 HR2 PAN2].
    pose proof (IH _ H2) as ED; subst D2.
    assert (EA : A'=A2) by (eapply (proj1 script_unique); [exact HR|exact HR2]); subst A2; reflexivity.
Qed.

Record LookupData {n} (G D : Ctx nat n) i : Type := {
  lookup_grade : nat;
  lookup_raw_type : typ D (G !! i) (𝓤 lookup_grade);
  lookup_certificate : NCert;
  lookup_checked : checkN (G !! i) lookup_certificate=true;
  lookup_readback : readN (G !! i) lookup_certificate=Some (D !! i);
  lookup_normal_type : typ D (D !! i) (𝓤 lookup_grade)
}.

Definition context_lookup n (G D : Ctx nat n) (H : ContextData G D) : forall i,LookupData G D i.
Proof.
  induction H as [|n G D A A' a d H IH PA HC HR PAN]; intro i.
  - dependent elimination i.
  - pose proof (proj1 (proj1 readback_formed _ _ _ _ HR)) as HNA.
    dependent elimination i as [fzero|fsucc i].
    + refine (@Build_LookupData _ (G & A) (D & A') fzero a _ d _ _ _).
      * exact (weakened _ _ _ _ PA _ _ PAN HNA).
      * change (checkN (shift A) d=true); unfold shift; rewrite (proj1 checks_rename); exact HC.
      * change (readN (shift A) d=Some (shift A')); unfold shift; rewrite (proj1 readback_rename),HR; reflexivity.
      * exact (weakened _ _ _ _ PAN _ _ PAN HNA).
    + destruct (IH i) as [b PB db HCb HRb PBN].
      refine (@Build_LookupData _ (G & A) (D & A') (fsucc i) b _ db _ _ _).
      * exact (weakened _ _ _ _ PB _ _ PAN HNA).
      * change (checkN (shift (G !! i)) db=true); unfold shift; rewrite (proj1 checks_rename); exact HCb.
      * change (readN (shift (G !! i)) db=Some (shift (D !! i))); unfold shift;
          rewrite (proj1 readback_rename),HRb; reflexivity.
      * exact (weakened _ _ _ _ PBN _ _ PAN HNA).
Defined.

Definition variable_packet n (G D : Ctx nat n) (H : ContextData G D) i : TypePacket D (var i) (G !! i).
Proof.
  destruct (context_lookup _ _ _ H i) as [a PA d HC HR PAN].
  exact {| normal_type:=D !! i; type_grade:=a; packet_typing:=typ_variable D i (context_wf _ _ _ H);
    raw_type_classifier:=PA; type_certificate:=d; type_checked:=HC; type_readback:=HR |}.
Defined.

Definition sort_packet n (D : Ctx nat n) i (W : wf D) : TypePacket D (𝓤 i) (𝓤 0) :=
  {| normal_type:=𝓤 0; type_grade:=0; packet_typing:=typ_sort D i W;
    raw_type_classifier:=typ_sort D 0 W; type_certificate:=NAtomic ASort;
    type_checked:=eq_refl; type_readback:=eq_refl |}.

End NormalizedSourcePackets.
Print Assumptions NormalizedSourcePackets.packet_sorted.
Print Assumptions NormalizedSourcePackets.typed_readback.
Print Assumptions NormalizedSourcePackets.packet_normalized.
Print Assumptions NormalizedSourcePackets.context_wf.
Print Assumptions NormalizedSourcePackets.context_unique.
Print Assumptions NormalizedSourcePackets.context_lookup.
Print Assumptions NormalizedSourcePackets.variable_packet.
Print Assumptions NormalizedSourcePackets.sort_packet.
