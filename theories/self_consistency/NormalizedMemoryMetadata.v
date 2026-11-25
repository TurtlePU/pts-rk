(** The extra fields retained by auxiliary typing memory are beta-normal.
    Administrative Keep propagation is allowed; it preserves field maxima.
    Thus normal auxiliary subjects have no hidden computational field growth. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction MemoryFieldCoverage
  PositiveNormalizationReadback NormalizationReadbackScripts
  NormalizedTypeJudgments NormalizedTypingMemory.
Module NormalizedMemoryMetadata.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  MemoryFieldCoverage.MemoryFieldCoverage
  PositiveNormalizationReadback.PositiveNormalizationReadback
  NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypingMemory.NormalizedTypingMemory.

Fixpoint quiet {n} (m:memory n):Prop:=match m with
| MSort _|MVar _=>True
| MPi A B|MLam A B=>quiet A /\ quiet B
| MApp f u=>quiet f /\ quiet u /\ isLambda (erase f)=false
| Keep t g=>quiet t /\ quiet g end.
Fixpoint metadata_normal {n} (m:memory n):Prop:=match m with
| MSort _|MVar _=>True
| MPi A B|MLam A B|MApp A B=>metadata_normal A /\ metadata_normal B
| Keep t g=>metadata_normal t /\ quiet g end.

Lemma quiet_parts n (m:memory n) : quiet m <-> normalb (erase m)=true /\ metadata_normal m.
Proof.
  induction m;cbn [quiet erase normalb metadata_normal];
    repeat rewrite andb_true_iff;try rewrite negb_true_iff;tauto.
Qed.
Lemma lambda_rename k n (rho:Fin k->Fin n) (t:Term nat k) : isLambda (rename rho t)=isLambda t.
Proof. destruct t;reflexivity. Qed.
Lemma quiet_rename k (m:memory k) : quiet m -> forall n rho,quiet (@memory_rename k n rho m).
Proof.
  induction m;cbn [quiet];intros HQ target rho;cbn [memory_rename quiet];try tauto.
  - destruct HQ;split;auto.
  - destruct HQ;split;auto.
  - destruct HQ as [HF [HU HL]];split;[auto|split;[auto|]].
    rewrite erase_rename,lambda_rename;exact HL.
  - destruct HQ;split;auto.
Qed.
Lemma embedded_quiet n (t:Term nat n) : normalb t=true -> quiet (embed t).
Proof.
  induction t;cbn [normalb embed quiet];intros HN;try exact I;
    repeat rewrite andb_true_iff in HN.
  - destruct HN;split;auto.
  - destruct HN;split;auto.
  - destruct HN as [[HF HU] HL];split;[auto|split;[auto|]].
    rewrite erase_embed;apply negb_true_iff,HL.
Qed.
Lemma from_subject n (G:Ctx nat n) t T (P:typ G t T) :
  metadata_normal (typing_memory P) -> normalb t=true -> quiet (typing_memory P).
Proof. intros HM HN;apply quiet_parts;rewrite (proj2 memory_erasure);auto. Qed.

Theorem retained_normal :
  (forall n (G:Ctx nat n) (W:wf G),quiet (context_memory W)) /\
  (forall n (G:Ctx nat n) t T (P:typ G t T),metadata_normal (typing_memory P)).
Proof.
  apply judgment_induction.
  - exact I.
  - intros n G A a PA IH HA;cbn [context_memory quiet];split;[exact I|].
    unfold memory_shift;apply quiet_rename;exact (from_subject _ _ _ _ PA IH HA).
  - intros;cbn [typing_memory metadata_normal quiet];tauto.
  - intros n G i W IH;cbn [typing_memory metadata_normal quiet];split;[tauto|].
    apply embedded_quiet;exact (proj1 judgment_normality _ _ W i).
  - intros n G Ann B A da a b PAnn IHAnn HR PB IHB.
    cbn [typing_memory metadata_normal quiet];split;[tauto|split;[exact I|]].
    apply embedded_quiet;exact (proj1 (proj1 readback_formed _ _ _ _ HR)).
  - intros n G Ann t A B da a b PAnn IHAnn HR PA IHA PB IHB HNB Pt IHt.
    cbn [typing_memory metadata_normal quiet];split;[tauto|split].
    + apply (from_subject _ _ _ _ PA IHA);exact (proj1 (proj1 readback_formed _ _ _ _ HR)).
    + exact (from_subject _ _ _ _ PB IHB HNB).
  - intros n G f u A B C du U a b dc Pf IHf Pu IHu PUN IHUN PA IHA PB IHB PC IHC HNC HR EC.
    pose proof (type_normal _ _ _ _ Pf) as HP;apply andb_true_iff in HP as [HA HB].
    cbn [typing_memory metadata_normal quiet];split.
    + split;[tauto|apply (from_subject _ _ _ _ PUN IHUN);
      exact (proj1 (proj1 readback_formed _ _ _ _ HR))].
    + split;[exact (from_subject _ _ _ _ PC IHC HNC)|split].
      * exact (from_subject _ _ _ _ PA IHA HA).
      * exact (from_subject _ _ _ _ PB IHB HB).
Qed.
Corollary normal_subject_memory n (G:Ctx nat n) t T (P:typ G t T) :
  normalb t=true -> quiet (typing_memory P).
Proof. apply from_subject,(proj2 retained_normal). Qed.

Theorem quiet_step n k (m p:memory n) : memory_step n k m p -> quiet m ->
  k=0 /\ erase m=erase p /\ quiet p /\ fields m=fields p.
Proof.
  intro HS;induction HS;intro HQ;cbn [quiet] in HQ.
  all: try match goal with IH:quiet ?x -> _ |- _ =>
    assert (HX:quiet x) by tauto;destruct (IH HX) as [HK [HE [HN HF]]] end.
  all: cbn [quiet erase fields];try rewrite <-HE;try rewrite <-HF.
  all: try solve [repeat split;try tauto;try congruence;lia].
  destruct HQ as [_ [_ HL]];discriminate HL.
Qed.
Theorem quiet_descendant n (m p:memory n) : memory_reduces n m p -> quiet m ->
  quiet p /\ erase m=erase p /\ fields m=fields p.
Proof.
  intro H;induction H;intro HQ;[auto|].
  destruct H as [k HS];destruct (quiet_step _ _ _ _ HS HQ) as [_ [HE [HN HF]]].
  destruct (IHRTC HN);intuition congruence.
Qed.
Corollary normal_subject_fields n (G:Ctx nat n) t T (P:typ G t T) p :
  normalb t=true -> memory_reduces n (typing_memory P) p ->
  fields p=fields (typing_memory P).
Proof.
  intros HN HR;destruct (quiet_descendant _ _ _ HR (normal_subject_memory _ _ _ _ P HN))
    as [_ [_ HE]];symmetry;exact HE.
Qed.
End NormalizedMemoryMetadata.
Print Assumptions NormalizedMemoryMetadata.retained_normal.
Print Assumptions NormalizedMemoryMetadata.normal_subject_memory.
Print Assumptions NormalizedMemoryMetadata.quiet_step.
Print Assumptions NormalizedMemoryMetadata.quiet_descendant.
Print Assumptions NormalizedMemoryMetadata.normal_subject_fields.
