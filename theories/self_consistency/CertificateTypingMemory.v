(** A source-initializable retained-memory decoration of ORIGINAL six-rule
    certificates. Every subject/type field of every typing premise is kept;
    conversion-code interiors are not claimed as typing fields. Equality
    traces retain their separate checked resource bounds. *)
From Stdlib Require Import Bool.Bool Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Preservation Ranks.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds Safety.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  CertificateSubstitution CertificateRankBounds CertificateClassifierErasure
  CertificateCacheCorrectness CertificateClassifierGrades CertificateNativeSafety
  CertificateMass CertificatePacketMass CertificateBetaMass NormalizedNativeProfile NormalizedTypingMemory
  PositiveNormalizationMemory PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.

Module CertificateTypingMemory.
Import NativeProofCodes.NativeProofCodes CertificateSubstitution.CertificateSubstitution
  CertificateRankBounds.CertificateRankBounds
  CertificateClassifierErasure.CertificateClassifierErasure
  CertificateCacheCorrectness.CertificateCacheCorrectness
  CertificateClassifierGrades.CertificateClassifierGrades
  CertificateNativeSafety.CertificateNativeSafety
  CertificateMass.CertificateMass CertificatePacketMass.CertificatePacketMass
  PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationMemoryTyping.PositiveNormalizationMemoryTyping
  PositiveNormalizationMemoryReduction.PositiveNormalizationMemoryReduction
  PositiveNormalizationMemoryConfluence.PositiveNormalizationMemoryConfluence
  PositiveNormalizationMemoryBounds.PositiveNormalizationMemoryBounds.

Definition attach_type {n} (p : Certificate n) (m : memory n) := Keep m (embed (type p)).

Fixpoint certificate_memory {n} (p : Certificate n) : memory n :=
  attach_type p
    (match p with
    | SortRule a=>MSort a
    | VariableRule i _=>MVar i
    | ProductRule _ _ _ _ p q=>MPi (certificate_memory p) (certificate_memory q)
    | AbstractionRule _ _ _ _ p q=>MLam (certificate_memory p) (certificate_memory q)
    | ApplicationRule _ _ _ _ p q=>MApp (certificate_memory p) (certificate_memory q)
    | ConversionRule _ _ _ _ p q _=>Keep (certificate_memory p) (certificate_memory q)
    end).

Theorem erasure n (p : Certificate n) : forall G,
  check G p=true -> erase (certificate_memory p)=subject p.
Proof.
  induction p; intros G HP; cbn [certificate_memory attach_type erase subject]; try reflexivity.
  all: cbn [check] in HP; repeat rewrite andb_true_iff in HP;
    repeat match goal with H : _ /\ _ |- _=>destruct H end.
  all: repeat match goal with H : matchesb _ _ _=true |- _=>apply matchesb_correct in H;destruct H end.
  all: rewrite (IHp1 G ltac:(assumption)).
  all: try rewrite (IHp2 (G & t) ltac:(assumption)).
  all: try rewrite (IHp2 G ltac:(assumption)).
  all: congruence.
Qed.

Theorem type_erasure n (p : Certificate n) :
  erase (NormalizedTypingMemory.NormalizedTypingMemory.type_payload (certificate_memory p))=type p.
Proof. destruct p; cbn [certificate_memory attach_type NormalizedTypingMemory.NormalizedTypingMemory.type_payload erase];apply erase_embed. Qed.

Fixpoint typing_fields {n} (p : Certificate n) :=
  Nat.max (nodes (subject p)) (Nat.max (nodes (type p))
    (match p with
    | SortRule _ | VariableRule _ _=>0
    | ProductRule _ _ _ _ p q | AbstractionRule _ _ _ _ p q |
      ApplicationRule _ _ _ _ p q | ConversionRule _ _ _ _ p q _=>
        Nat.max (typing_fields p) (typing_fields q)
    end)).

Theorem fields_retained n (p : Certificate n) : forall G,
  check G p=true -> typing_fields p<=memory_nodes (certificate_memory p).
Proof.
  induction p; intros G HP.
  all: match goal with HP : check _ ?p=true |- _=>pose proof (erase_nodes _ (certificate_memory p)) as HS end.
  all: rewrite (erasure _ _ _ HP) in HS.
  all: cbn [typing_fields]; apply Nat.max_lub; [exact HS|].
  all: apply Nat.max_lub.
  all: try solve [cbn [certificate_memory attach_type memory_nodes];rewrite embed_nodes;lia].
  all: cbn [check] in HP; repeat rewrite andb_true_iff in HP;
    repeat match goal with H : _ /\ _ |- _=>destruct H end.
  all: specialize (IHp1 G ltac:(assumption)).
  all: first [specialize (IHp2 (G & t) ltac:(assumption))|specialize (IHp2 G ltac:(assumption))].
  all: cbn [certificate_memory attach_type memory_nodes];lia.
Qed.

Lemma attach_safe n G (p : Certificate n) H R m :
  @wf nat RankSorts n G -> check G p=true -> valid_environment G H ->
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  erase m=subject p -> GarbageSafe G m (S (S R)) ->
  MemorySafe G (attach_type p m) (S (S R)).
Proof.
  intros WG HP HH HG HR HE EM GM; unfold attach_type.
  pose proof (execution_classifier _ p G H HP HH) as PC.
  apply NormalizedTypingMemory.NormalizedTypingMemory.keep_safe with (U:=𝓤 (fst (execute p G H))).
  - split; [rewrite EM|exact GM].
    eapply safe_monotone; [exact (certificate_safe _ p G H R WG HP HH HG HR HE)|lia].
  - apply memory_safe_embed; exact (certificate_type_safe _ p G H R WG HP HH HG HR HE).
  - rewrite erase_embed; exact (checked_typing _ _ _ _ _ PC).
Qed.

Theorem memory_safe n (p : Certificate n) : forall G H R,
  @wf nat RankSorts n G -> check G p=true -> valid_environment G H ->
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  MemorySafe G (certificate_memory p) (S (S R)).
Proof.
  induction p as [n a|n i A|n A B a b p IHp q IHq|
    n A t B a p IHp q IHq|n t u A B p IHp q IHq|
    n t A B a p IHp q IHq e]; intros G H R WG HP HH HG HR HE.
  all: pose proof HP as HC; pose proof HR as Hrank;
    cbn [certificate_memory]; apply attach_safe with (H:=H);
      try assumption.
  all: try solve [exact (erasure _ _ _ HC)].
  all: try reflexivity; try exact I.
  all: cbn [check] in HP; repeat rewrite andb_true_iff in HP;
    cbn [certificate_rank maximum fold_right] in HR;
    repeat rewrite Nat.max_lub_iff in HR.
  - destruct HP as [[[HP HQ] EP] EQ]; apply matchesb_correct in EP,EQ.
    pose proof (checked_typing _ _ _ _ _ (conj HP EP)) as PA.
    assert (WL : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons;eassumption).
    pose proof (extended_valid _ _ _ _ _ _ HH (conj HP EP)) as HL.
    pose proof (extend_grades n H a p R ltac:(tauto) ltac:(tauto) HE) as EL.
    destruct (IHp G H R WG HP HH HG ltac:(tauto) HE) as [SP GP].
    destruct (IHq (G & A) (extend H a p) R WL HQ HL
      ltac:(cbn [context_rank];apply Nat.max_lub;tauto) ltac:(tauto) EL) as [SQ GQ].
    cbn [GarbageSafe]; rewrite (erasure _ _ _ HP),(proj1 EP); auto.
  - destruct HP as [[[HP HQ] EP] EQ]; apply matchesb_correct in EP,EQ.
    pose proof (checked_typing _ _ _ _ _ (conj HP EP)) as PA.
    assert (WL : @wf nat RankSorts (S n) (G & A)) by (eapply wf_cons;eassumption).
    pose proof (extended_valid _ _ _ _ _ _ HH (conj HP EP)) as HL.
    pose proof (extend_grades n H a p R ltac:(tauto) ltac:(tauto) HE) as EL.
    destruct (IHp G H R WG HP HH HG ltac:(tauto) HE) as [SP GP].
    destruct (IHq (G & A) (extend H a p) R WL HQ HL
      ltac:(cbn [context_rank];apply Nat.max_lub;tauto) ltac:(tauto) EL) as [SQ GQ].
    cbn [GarbageSafe]; rewrite (erasure _ _ _ HP),(proj1 EP); auto.
  - destruct HP as [[[HP HQ] EP] EQ].
    destruct (IHp G H R WG HP HH HG ltac:(tauto) HE) as [SP GP].
    destruct (IHq G H R WG HQ HH HG ltac:(tauto) HE) as [SQ GQ].
    cbn [GarbageSafe]; auto.
  - destruct HP as [[[[[[HP HQ] EP] EQ] HEC] ES] ET].
    destruct (IHp G H R WG HP HH HG ltac:(tauto) HE) as [SP GP].
    destruct (IHq G H R WG HQ HH HG ltac:(tauto) HE) as [SQ GQ].
    cbn [GarbageSafe];split;[exact GP|];split;[exact GQ|].
    exists (type q);split;[rewrite (erasure _ _ _ HQ);exact (certificate_sound _ _ HQ)|exact SQ].
Qed.

Theorem memory_mass n (p : Certificate n) : forall M,
  certificate_mass p<=M -> memory_nodes (certificate_memory p)<=4*certificate_mass p*(M*M).
Proof.
  induction p; intros M HM.
  all: lazymatch goal with HM : certificate_mass ?p <= ?cap |- _ =>
    pose proof (certificate_mass_positive _ p) as Hpos;
    assert (HT : nodes (type p)<=cap*cap) by
      (eapply Nat.le_trans;[apply CertificateBetaMass.CertificateBetaMass.type_mass|];
       replace (cap*cap) with (cap^2) by (cbn [Nat.pow];lia);
       apply Nat.pow_le_mono_l;exact HM) end.
  all: assert (HMpos : 1<=M) by lia.
  all: cbn [certificate_mass] in HM |- *.
  all: try specialize (IHp1 M ltac:(lia)).
  all: try specialize (IHp2 M ltac:(lia)).
  all: cbn [certificate_memory attach_type memory_nodes];rewrite embed_nodes;nia.
Qed.

Corollary memory_cubic_mass n (p : Certificate n) :
  memory_nodes (certificate_memory p)<=4*certificate_mass p^3.
Proof.
  pose proof (memory_mass _ p _ (Nat.le_refl _));cbn [Nat.pow] in *;nia.
Qed.

Theorem memory_normalizes n (p : Certificate n) G H R :
  @wf nat RankSorts n G -> check G p=true -> valid_environment G H ->
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  memory_normal (memory_rounds (S (S (S R))) (certificate_memory p))=true.
Proof.
  intros WG HP HH HG HR HE.
  eapply NormalizedNativeProfile.NormalizedNativeProfile.rank_safe_memory_normal;
    [exact WG|rewrite (erasure _ _ _ HP);exact (certificate_sound _ _ HP)|].
  exact (memory_safe _ p G H R WG HP HH HG HR HE).
Qed.

Theorem descendant_bound n (p : Certificate n) G H R v :
  @wf nat RankSorts n G -> check G p=true -> valid_environment G H ->
  context_rank G<=R -> certificate_rank p<=R -> (forall i,result_grade (H i)<=R) ->
  memory_reduces n (certificate_memory p) v ->
  memory_nodes v<=tower (R+3) (8*certificate_mass p^3+2).
Proof.
  intros WG HP HH HG HR HE EV; eapply Nat.le_trans.
  - exact (normal_form_bounds_reduct _ _ _ _ (memory_rounds_reduces _ _ _)
      (memory_normalizes _ p G H R WG HP HH HG HR HE) EV).
  - eapply Nat.le_trans;[apply memory_rounds_nodes|].
    replace (S (S (S R))) with (R+3) by lia.
    apply tower_monotone;pose proof (memory_cubic_mass _ p);lia.
Qed.

End CertificateTypingMemory.
Print Assumptions CertificateTypingMemory.erasure.
Print Assumptions CertificateTypingMemory.type_erasure.
Print Assumptions CertificateTypingMemory.fields_retained.
Print Assumptions CertificateTypingMemory.memory_safe.
Print Assumptions CertificateTypingMemory.memory_mass.
Print Assumptions CertificateTypingMemory.memory_cubic_mass.
Print Assumptions CertificateTypingMemory.memory_normalizes.
Print Assumptions CertificateTypingMemory.descendant_bound.
