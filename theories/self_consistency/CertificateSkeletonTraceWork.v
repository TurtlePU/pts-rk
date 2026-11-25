(** Actual costed composition of raw skeleton visits. The resource premise
    bounds only the supplied instruction sources; no accepted history or
    normalization success is needed for the output/work estimate itself. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass CertificateStructureMass
  CertificateTraversalCost CertificateTypingSkeleton CertificateSkeletonPacketCost CertificateSkeletonExecution
  CertificateSkeletonWorkEnvelope CertificateSkeletonOutputBound CertificateSkeletonWorkBound
  CertificateSkeletonTransport CertificateSkeletonPaths CertificateParallelTraces.

Module CertificateSkeletonTraceWork.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass CertificateStructureMass.CertificateStructureMass
  CertificateTraversalCost.CertificateTraversalCost CertificateTypingSkeleton.CertificateTypingSkeleton
  CertificateSkeletonPacketCost.CertificateSkeletonPacketCost CertificateSkeletonWorkEnvelope.CertificateSkeletonWorkEnvelope
  CertificateSkeletonOutputBound.CertificateSkeletonOutputBound CertificateSkeletonWorkBound.CertificateSkeletonWorkBound
  CertificateParallelTraces.CertificateParallelTraces CertificateSkeletonExecution.CertificateSkeletonExecution.

Fixpoint follow_run {n} (ss : list (instruction n)) (G : Ctx nat n) (p : Certificate n) : option (Certificate n)*nat :=
  match ss with
  | Datatypes.nil=>build1 (@Some _) (strip_run p)
  | Datatypes.cons s ss=>let r:=run s G p in
      match fst r with
      | None=>(None,1+snd r)
      | Some q=>let rest:=follow_run ss G q in (fst rest,1+snd r+snd rest)
      end
  end.
Fixpoint work_depth {n} (ss : list (instruction n)) :=
  match ss with Datatypes.nil=>1|Datatypes.cons s ss=>S (S (weight s+work_depth ss)) end.
Fixpoint sources_bounded {n} (ss : list (instruction n)) K :=
  match ss with Datatypes.nil=>True|Datatypes.cons s ss=>nodes (source s)<=K /\ sources_bounded ss K end.

Theorem follow_value n (ss : list (instruction n)) : forall G p,
  fst (follow_run ss G p)=CertificateSkeletonPaths.follow ss G p.
Proof.
  induction ss as [|s ss IH]; intros; cbn [follow_run CertificateSkeletonPaths.follow build1 fst].
  - rewrite strip_value; reflexivity.
  - rewrite run_value; destruct (CertificateSkeletonTransport.visit s G p); cbn [fst]; auto.
Qed.

Lemma pad X K : 2^K+64<=X -> 3*X+2^K+64<=advance X.
Proof. intro H; unfold advance; cbn [Nat.pow]; nia. Qed.
Lemma envelope_shift k X : envelope k (advance X)=envelope (S k) X.
Proof.
  change (envelope k (envelope 1 X)=envelope (S k) X).
  rewrite <-envelope_add; f_equal; lia.
Qed.

Lemma single_bound n (s : instruction n) G p X K :
  2^K+64<=X -> context_mass G<=X -> structure_mass p<=X -> nodes (source s)<=K ->
  snd (run s G p)<=envelope (S (weight s)) X /\
  forall q,fst (run s G p)=Some q -> structure_mass q<=envelope (S (weight s)) X.
Proof.
  intros HX HG HP HK; pose proof (nat_le_exp K) as PK.
  apply call_bounds with (M:=3*X) (K:=K); try lia.
  - apply run_work; lia.
  - rewrite <-envelope_shift; apply envelope_base,pad,HX.
Qed.

Theorem follow_bound n (ss : list (instruction n)) : forall G p X K,
  2^K+64<=X -> context_mass G<=X -> structure_mass p<=X -> sources_bounded ss K ->
  snd (follow_run ss G p)<=envelope (work_depth ss) X /\
  forall q,fst (follow_run ss G p)=Some q -> structure_mass q<=envelope (work_depth ss) X.
Proof.
  induction ss as [|s ss IH]; intros G p X K HX HG HP HS.
  - cbn [follow_run work_depth build1 fst snd envelope]; split.
    + pose proof (strip_work _ p); pose proof (advance_inflation X); lia.
    + intros q E; injection E as <-; rewrite strip_value,strip_structure; pose proof (advance_inflation X); lia.
  - destruct HS as [HK HT].
    destruct (single_bound _ s G p X K HX HG HP HK) as [WR MR].
    set (D:=envelope (S (weight s)) X) in *.
    assert (HD : X<=D) by apply envelope_inflation.
    set (Y:=envelope (work_depth ss) D).
    assert (DY : D<=Y) by apply envelope_inflation.
    assert (EQ : envelope (work_depth (Datatypes.cons s ss)) X=advance Y).
    { unfold Y,D; rewrite <-envelope_add; cbn [work_depth].
      change (envelope (S (S (weight s+work_depth ss))) X=
        envelope (S (work_depth ss+S (weight s))) X); f_equal; lia. }
    rewrite EQ; cbn [follow_run]; destruct (run s G p) as [[q|] c] eqn:ER; cbn [fst snd] in WR,MR|-*.
    + specialize (MR q eq_refl).
      destruct (IH G q D K ltac:(lia) ltac:(lia) MR HT) as [WT MT]; fold Y in WT,MT.
      split.
      * pose proof (advance_inflation Y).
        eapply Nat.le_trans with (m:=1+2*Y); [lia|]. unfold advance; cbn [Nat.pow]; nia.
      * intros z E; specialize (MT z E); pose proof (advance_inflation Y); lia.
    + split; [|intros z E;discriminate]. pose proof (advance_inflation Y); lia.
Qed.

Theorem depth_bound n (ss : list (instruction n)) K : sources_bounded ss K ->
  work_depth ss<=1+(2*K+2)*length ss.
Proof.
  induction ss as [|s ss IH]; cbn [sources_bounded work_depth length]; [lia|].
  intros [HK HS]; specialize (IH HS); pose proof (instruction_weight _ s); nia.
Qed.

End CertificateSkeletonTraceWork.
Print Assumptions CertificateSkeletonTraceWork.follow_value.
Print Assumptions CertificateSkeletonTraceWork.follow_bound.
Print Assumptions CertificateSkeletonTraceWork.depth_bound.
