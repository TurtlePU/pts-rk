(** A field of the declaration-completed source may be open, even when the
    binary proof is closed. Following a field address carries its scope into
    the worker. Its binary ceiling then applies to every partial call. *)
From Stdlib Require Import Arith.PeanoNat Lia Lists.List.
From PTSrk Require Import Syntax Context AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitProofChecker
  ExplicitRuleCodes ProofBinaryCodec CompletedMemoryInitialization MemoryCoreReduction
  PositiveNormalizationMemory PositiveNormalizationReductionProfile
  OriginalMemoryWorkerProfile NormalFormWorkerWork NormalFormWorkCarrier
  NormalFormPartialCalls NormalFormProfileFuel ElementaryTowerEnvelopes.

Module BinaryPartialWorkerBounds.
Import PositiveNormalizationMemory.PositiveNormalizationMemory
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  OriginalMemoryWorkerProfile.OriginalMemoryWorkerProfile
  NormalFormPartialCalls.NormalFormPartialCalls NormalFormProfileFuel.NormalFormProfileFuel
  NormalFormWorkerWork.NormalFormWorkerWork NormalFormWorkCarrier.NormalFormWorkCarrier
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Definition scoped := sigT (Term nat).
Definition pack {k} (s : Term nat k) : scoped := existT _ k s.

Fixpoint field {n} (m : memory n) (path : list bool) : option scoped :=
  match path with
  | List.nil => Some (pack (erase m))
  | List.cons r p => match m with
    | MPi a b | MLam a b => if r then field b p else field a p
    | MApp a b | Keep a b => if r then field b p else field a p
    | _ => None end
  end.

Definition field_property B (entry : option scoped) :=
  match entry with Some (existT _ _ s) => Profile s B B | None => True end.

Lemma field_profile n (m : memory n) B : profiled m B ->
  forall p, field_property B (field m p).
Proof.
  induction m; intros HP [|side p]; cbn [field field_property pack];
    try exact (root_profile _ _ _ HP); try exact I.
  all: destruct side; first [apply IHm2 | apply IHm1]; cbn [profiled] in HP; tauto.
Qed.

Definition input c := match c with
  | Replace _ t sigma => pack (replace sigma t)
  | Apply _ f u => pack (app f u)
  end.

Definition source_height p := 6 * ProofBinaryCodec.bitlength p + 63.
Definition cap p := tower (source_height p) 2.

Lemma ceiling_tower h : ceiling (tower h 2) <= tower (h+17) 2.
Proof.
  pose (x:= Input 0).
  pose (e:=Power (Constant 4)
    (Sum (Sum (Product x (Sum x (Constant 2))) x) (Constant 1))).
  pose proof (expression_bound e h 4 (fun _=>tower h 2)
    ltac:(intro; apply tower_monotone; lia) ltac:(unfold e,x; reflexivity)) as bound.
  change (ceiling (tower h 2) <= tower (h+15) 9) in bound.
  eapply Nat.le_trans; [exact bound|].
  replace (h+17) with (h+15+2) by lia.
  rewrite (tower_composition (h+15) 2 2). apply tower_monotone. change (9<=16); lia.
Qed.

Section Binary.
Variable c : StructuralCodes.code.
Variable HC : ExplicitProofChecker.ExplicitProofChecker.check c = true.
Variables t A : Term nat 0.
Variable E : ExplicitProofChecker.ExplicitProofChecker.claim c =
  ExplicitRuleCodes.ExplicitRuleCodes.encode_judgment
    (ExplicitRuleCodes.ExplicitRuleCodes.TypingJudgment ε t A).
Variable p : nat.
Variable HD : ProofBinaryCodec.decode p = Some c.
Let source := CompletedMemoryInitialization.CompletedMemoryInitialization.initial_memory c HC t A E.
Variable m : memory 0.
Variable trace : RTC MemoryCoreReduction.MemoryCoreReduction.transition source m.
Variable addr : list bool.

Lemma initial_profile q : field m addr = Some (input q) -> input_profile (cap p) (cap p) q.
Proof.
  intro EQ. pose proof (field_profile _ m _ (binary_fields c HC t A E p m HD trace) addr) as HP.
  rewrite EQ in HP. destruct q; exact HP.
Qed.

Theorem partial_worker q d : field m addr = Some (input q) ->
  RTC calls q d -> subject_nodes d <= cap p.
Proof. intros root path. exact (partial_subject _ _ _ _ path (initial_profile _ root)). Qed.

Theorem partial_worker_depth q d j : field m addr = Some (input q) ->
  path_length j q d -> j + phase (cap p) d <= phase (cap p) q.
Proof. intros root path. exact (partial_depth _ _ _ _ _ path (initial_profile _ root)). Qed.

Theorem partial_work q d w : field m addr = Some (input q) ->
  RTC calls q d -> fuel q <= cap p -> costed d w ->
  w <= tower (6 * ProofBinaryCodec.bitlength p + 80) 2.
Proof.
  intros entry path rank work.
  pose proof (initial_profile q entry) as HP.
  pose proof (partial_profile _ _ _ _ path HP) as descendant.
  eapply Nat.le_trans; [apply (work_ceiling _ _ _ _ descendant work); eapply Nat.le_trans; [apply fuel_nonincreasing; exact path|exact rank]|].
  unfold cap,source_height. replace (6 * ProofBinaryCodec.bitlength p + 80)
    with (6 * ProofBinaryCodec.bitlength p + 63 + 17) by lia. apply ceiling_tower.
Qed.

(** Fuel equal to the independent profile height suffices. At a prescribed
    smaller rank, [partial_worker] still covers every attempted call. *)
Theorem replacement_from_field k n (s : Term nat k) (sigma : Fin k -> Term nat n) :
  field m addr = Some (pack (replace sigma s)) ->
  exists v w, ReplaceWork (cap p) k n s sigma v w /\
    nodes v <= cap p /\ w <= tower (6 * ProofBinaryCodec.bitlength p + 80) 2.
Proof.
  intro EQ. pose proof (initial_profile (Replace (cap p) s sigma) EQ) as HP.
  destruct (replacement_total (cap p) _ _ _ _ _ _ HP (Nat.le_refl _)) as [v [w [run [_ size]]]].
  exists v,w; split; [exact run|]. split; [exact size|].
  apply (partial_work (Replace (cap p) s sigma) (Replace (cap p) s sigma) w EQ (rtc_refl _ _) (Nat.le_refl _)).
  exists v; exact run.
Qed.
End Binary.
End BinaryPartialWorkerBounds.
Print Assumptions BinaryPartialWorkerBounds.partial_worker.
Print Assumptions BinaryPartialWorkerBounds.partial_worker_depth.
Print Assumptions BinaryPartialWorkerBounds.partial_work.
Print Assumptions BinaryPartialWorkerBounds.replacement_from_field.
