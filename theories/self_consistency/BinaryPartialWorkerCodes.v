(** EA term-code bounds for all original reducts of an attempted worker call.
    Descending under a binder consumes a syntax constructor and increases the
    output scope by one. Tracking their sum keeps the bound independent of
    the path length and of the worker's rank allowance. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction AbstractRewriting Congruence.
From PTSrk.NormalizationComplexity Require Import Rank Literals Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  ProofBinaryCodec ExplicitProofChecker ExplicitRuleCodes ExplicitTranslationExecution
  CertificateRankBounds CertificateCacheGrades CertificateTypingMemory CertificateMassEncoding
  CompiledMemoryInitialization MemoryContextCompletion CompletedMemoryInitialization
  PositiveNormalizationMemory MemoryScopeCoverage MemoryLiteralBounds MemoryMetadataNormalization
  MemoryCoreReduction OriginalMemoryWorkerProfile PositiveNormalizationReductionProfile
  NormalFormPartialCalls BinaryPartialWorkerBounds ArithmeticTreeCodes ReadbackTreeCodeEnvelope
  ElementaryTowerEnvelopes.

Module BinaryPartialWorkerCodes.
Import RankEstimate NativeProofCodes.NativeProofCodes CertificateTypingMemory.CertificateTypingMemory
  CertificateRankBounds.CertificateRankBounds PositiveNormalizationMemory.PositiveNormalizationMemory
  MemoryLiteralBounds.MemoryLiteralBounds MemoryScopeCoverage.MemoryScopeCoverage
  MemoryContextCompletion.MemoryContextCompletion MemoryCoreReduction.MemoryCoreReduction
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  NormalFormPartialCalls.NormalFormPartialCalls BinaryPartialWorkerBounds.BinaryPartialWorkerBounds
  OriginalMemoryWorkerProfile.OriginalMemoryWorkerProfile
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Lemma certificate_literals n (p : Certificate n) :
  literals (certificate_memory p) <= S (certificate_rank p).
Proof.
  induction p; match goal with |- literals (certificate_memory ?s) <= _ =>
    pose proof (CertificateCacheGrades.CertificateCacheGrades.type_rank _ s) end;
    cbn [certificate_memory attach_type literals]; rewrite embedded;
    cbn [certificate_rank maximum fold_right literals] in *; lia.
Qed.

Lemma complete_literals n (m : memory n) : forall H R, literals m<=R ->
  (forall i, literals (H i)<=R) -> literals (complete m H)<=R.
Proof.
  induction m; intros H R HM HE; cbn [complete literals] in *; try lia.
  - apply Nat.max_lub; [apply IHm1; auto; lia|].
    apply IHm2; [lia|]. intro i; dependent elimination i; unfold extend, memory_shift;
      cbn [fin_match]; rewrite renamed; auto; apply IHm1; auto; lia.
  - apply Nat.max_lub; [lia|apply HE].
  - apply Nat.max_lub; [apply IHm1; auto; lia|].
    apply IHm2; [lia|]. intro i; dependent elimination i; unfold extend, memory_shift;
      cbn [fin_match]; rewrite renamed; auto; apply IHm1; auto; lia.
  - apply Nat.max_lub; [apply IHm1|apply IHm2]; auto; lia.
  - apply Nat.max_lub; [apply IHm1|apply IHm2]; auto; lia.
Qed.

Lemma trace_literals n (m M : memory n) : RTC transition m M -> literals M<=literals m.
Proof.
  intro H; induction H as [|m u v step tail IH]; [lia|].
  eapply Nat.le_trans; [exact IH|]. destruct step as [p m u HC|m u HC].
  - rewrite (reduction_literals _ _ _ (MemoryMetadataNormalization.MemoryMetadataNormalization.reduces _ _ _ HC)),
      (reduction_literals _ _ _ (MemoryCoreReduction.MemoryCoreReduction.reduces _ m p)); reflexivity.
  - apply covered_literals, HC.
Qed.

Definition field_measures R K (entry : option scoped) : Prop := match entry with
  | Some (existT _ n t) => maxRankLiteral t<=R /\ n<=K
  | None => True end.

Lemma measured_field n (m : memory n) : forall p R K, literals m<=R -> scopes m<=K ->
  field_measures R K (field m p).
Proof.
  induction m; intros [|side p] R K HR HK; cbn [field field_measures pack]; try exact I.
  all: try solve [split; [eapply Nat.le_trans; [apply erased|exact HR]|
    eapply Nat.le_trans; [apply root_scope|exact HK]]].
  all: destruct side; cbn [literals scopes] in *; first [apply IHm2|apply IHm1]; lia.
Qed.

Definition guarded {n} R K (t : Term nat n) : Prop :=
  maxRankLiteral t<=R /\ forall v, reduces_to nat n t v -> n+nodes v<=K.
Definition guards R K (x : scoped) := match x with existT _ _ t => guarded R K t end.

Lemma guarded_reduct n R K (t u : Term nat n) :
  reduces_to nat n t u -> guarded R K t -> guarded R K u.
Proof.
  intros HR [HL HN]; split; [pose proof (literal_reduction _ _ HR); lia|].
  intros v HV; apply HN; eapply rtc_trans; eassumption.
Qed.

Ltac guard_child HL HN wrapper :=
  split; [cbn [maxRankLiteral] in HL; lia|];
  let v := fresh "endpoint" in let HV := fresh "reduction" in
  intros v HV; specialize (HN (wrapper v) ltac:(cbn beta; cong_simple; exact HV));
  cbn [nodes] in HN; lia.

Lemma child_guards c d R K : calls c d -> guards R K (input c) -> guards R K (input d).
Proof.
  intros edge; destruct edge; cbn [input pack guards replace].
  - destruct kind; cbn [bind replace]; intros [HL HN].
    + guard_child HL HN (fun x => Π x (replace (transpose sigma) b)).
    + guard_child HL HN (fun x => lam x (replace (transpose sigma) b)).
  - destruct kind; cbn [bind replace]; intros [HL HN].
    + guard_child HL HN (fun x => Π (replace sigma A) x).
    + guard_child HL HN (fun x => lam (replace sigma A) x).
  - intros [HL HN]; guard_child HL HN (fun x => app x (replace sigma u)).
  - intros [HL HN]; guard_child HL HN (app (replace sigma f)).
  - intro HG; eapply guarded_reduct; [|exact HG].
    cong_par; first [solve [eapply (proj1 work_reduces); eassumption]|typeclasses eauto].
  - intro HG; eapply guarded_reduct; [apply rtc_in, step_beta|exact HG].
Qed.

Lemma path_guards c d R K : RTC calls c d -> guards R K (input c) -> guards R K (input d).
Proof.
  intro HR; induction HR; [auto|intro HG; apply IHHR; eapply child_guards; eassumption].
Qed.

Definition code_tree_bound K := 3*(3*K+1)*(2*K).

Lemma code_tower h : ReadbackTreeCodeEnvelope.ReadbackTreeCodeEnvelope.envelope
  (code_tree_bound (tower h 2)) <= tower (h+23) 2.
Proof.
  pose (x:=Input 0).
  pose (size:=Product (Product (Constant 3) (Sum (Product (Constant 3) x) (Constant 1)))
    (Product (Constant 2) x)).
  pose (e:=Power (Constant 2) (Product (Constant 6) (Power (Constant 4) size))).
  pose proof (expression_bound e h 6 (fun _=>tower h 2)
    ltac:(intro; apply tower_monotone; lia) ltac:(unfold e,size,x; reflexivity)) as HE.
  change (ReadbackTreeCodeEnvelope.ReadbackTreeCodeEnvelope.envelope (code_tree_bound (tower h 2))
    <= tower (h+21) 13) in HE.
  eapply Nat.le_trans; [exact HE|].
  replace (h+23) with (h+21+2) by lia; rewrite (tower_composition (h+21) 2 2).
  apply tower_monotone; change (13<=16); lia.
Qed.

Lemma binary_literal_cap p : ProofBinaryCodec.bitlength p+2 <= cap p.
Proof.
  assert (E : forall x, S x<=2^x) by (induction x; [reflexivity|rewrite Nat.pow_succ_r'; lia]).
  assert (HT : forall h, h+2<=tower h 2).
  { induction h; [reflexivity|cbn [tower]; specialize (E (tower h 2)); lia]. }
  unfold cap, source_height; specialize (HT (6*ProofBinaryCodec.bitlength p+63)); lia.
Qed.

Section Binary.
Variable c : StructuralCodes.code.
Variable HC : ExplicitProofChecker.ExplicitProofChecker.check c=true.
Variables t A : Term nat 0.
Variable E : ExplicitProofChecker.ExplicitProofChecker.claim c=
  ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment
    (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Variable p : nat.
Variable HD : ProofBinaryCodec.decode p=Some c.
Let source := CompletedMemoryInitialization.CompletedMemoryInitialization.initial_memory c HC t A E.
Variable m : memory 0.
Variable trace : RTC transition source m.
Variable addr : list bool.

Lemma root_guards q : field m addr=Some (input q) ->
  guards (ProofBinaryCodec.bitlength p+2) (2*cap p) (input q).
Proof.
  intro EQ.
  assert (HL : literals source<=ProofBinaryCodec.bitlength p+2).
  { apply complete_literals; [|intro i; inversion i].
    eapply Nat.le_trans; [apply certificate_literals|].
    destruct (ExplicitTranslationExecution.binary_data c HC 0 ε t A E p HD) as [_ [HR _]]; lia. }
  pose proof (trace_literals _ _ _ trace) as Htrace.
  pose proof (binary_shared c HC t A E p m HD trace) as HS.
  pose proof (scopes_bounded _ _ _ HS) as HK.
  pose proof (measured_field _ m addr (ProofBinaryCodec.bitlength p+2) (cap p)
    ltac:(lia) ltac:(exact HK)) as Hloc.
  pose proof (field_profile _ m _ (shared_fields _ _ _ HS) addr) as HP.
  rewrite EQ in Hloc,HP. destruct (input q) as [k s]; destruct Hloc as [HR HG].
  split; [exact HR|]. intros v HV; destruct (rtc_steps _ _ _ HV) as [j Hj].
  destruct (HP j v Hj) as [_ Hv]; change (nodes v<=cap p) in Hv; lia.
Qed.

Theorem partial_reduct_code q d n (u v : Term nat n) :
  field m addr=Some (input q) -> RTC calls q d -> input d=pack u ->
  reduces_to nat n u v ->
  maxRankLiteral v<=ProofBinaryCodec.bitlength p+2 /\ n+nodes v<=2*cap p /\
  ArithmeticTreeCodes.ArithmeticTreeCodes.encode (encode_term v)
    < tower (6*ProofBinaryCodec.bitlength p+86) 2.
Proof.
  intros EQ path entry reduct.
  pose proof (path_guards _ _ _ _ path (root_guards _ EQ)) as HG.
  rewrite entry in HG; destruct HG as [HL HN].
  pose proof (literal_reduction _ _ reduct) as HV; specialize (HN _ reduct).
  assert (HR : maxRankLiteral v<=ProofBinaryCodec.bitlength p+2) by lia.
  split; [exact HR|split; [exact HN|]].
  pose proof (CertificateMassEncoding.CertificateMassEncoding.term_code_cap _ v _ _ HR HN) as HS.
  pose proof (binary_literal_cap p) as HLcap.
  assert (HB : code_size (encode_term v)<=code_tree_bound (cap p)).
  { unfold code_tree_bound; nia. }
  eapply Nat.lt_le_trans; [exact (ReadbackTreeCodeEnvelope.ReadbackTreeCodeEnvelope.tree_bound _ _ HB)|].
  unfold cap, source_height; replace (6*ProofBinaryCodec.bitlength p+86)
    with (6*ProofBinaryCodec.bitlength p+63+23) by lia; apply code_tower.
Qed.
End Binary.
End BinaryPartialWorkerCodes.
Print Assumptions BinaryPartialWorkerCodes.certificate_literals.
Print Assumptions BinaryPartialWorkerCodes.path_guards.
Print Assumptions BinaryPartialWorkerCodes.root_guards.
Print Assumptions BinaryPartialWorkerCodes.partial_reduct_code.
