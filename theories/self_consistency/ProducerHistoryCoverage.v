(** Every literal source/worker history record has a scoped reachable subject.
    Source acceptance supplies exact premise fields; no producer success is
    assumed, and Conversion keeps the existing single-child behavior. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy
  PositiveNormalizationExecutionTrace PositiveNormalizationExecution PositiveNormalizationSourceExecution
  PositiveNormalizationSourceCoverage WorkerReachability WorkerHistoryCoverage.

Module ProducerHistoryCoverage.
Import NativeProofCodes.NativeProofCodes PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecution.PositiveNormalizationExecution PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
  PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage WorkerReachability.WorkerReachability
  WorkerHistoryCoverage.WorkerHistoryCoverage.
Section Source.
Context {k : nat} (base : Ctx nat k) (source : Term nat k).
Theorem produce_covered n (p : Certificate n) : forall G,check G p=true ->
  located base source G (subject p) -> covered base source (execution (produce_run G p)).
Proof.
  induction p as [n i|n i A|n A B a b p IHP q IHQ|n A t B r p IHP q IHQ|
    n f u A B p IHP q IHQ|n t A B r p IHP q IHQ e];intros G HC HR;cbn [produce_run].
  - apply cover_source;[exact HR|constructor].
  - apply cover_source;[exact HR|constructor].
  - cbn [check] in HC;repeat rewrite andb_true_iff in HC.
    destruct HC as [[[CP CQ] MP] MQ];apply matchesb_correct in MP as [SP TP],MQ as [SQ TQ].
    destruct (product_parts _ _ _ _ _ _ HR) as [HA HB].
    apply cover_source;[exact HR|constructor;[|constructor;[|constructor]]].
    + apply IHP;[exact CP|rewrite SP;exact HA].
    + apply IHQ;[exact CQ|rewrite SQ;exact HB].
  - cbn [check] in HC;repeat rewrite andb_true_iff in HC.
    destruct HC as [[[CP CQ] MP] MQ];apply matchesb_correct in MP as [SP TP],MQ as [SQ TQ].
    destruct (lambda_parts _ _ _ _ _ _ HR) as [HA HB].
    apply cover_source;[exact HR|constructor;[|constructor;[|constructor]]].
    + apply IHP;[exact CP|rewrite SP;exact HA].
    + apply IHQ;[exact CQ|rewrite SQ;exact HB].
  - cbn [check] in HC;repeat rewrite andb_true_iff in HC.
    destruct HC as [[[CP CQ] MP] MQ];apply matchesb_correct in MP as [SP TP],MQ as [SQ TQ].
    destruct (application_parts _ _ _ _ _ _ HR) as [HF HU].
    pose proof (IHP G CP ltac:(rewrite SP;exact HF)) as FP.
    pose proof (IHQ G CQ ltac:(rewrite SQ;exact HU)) as UP.
    destruct (outcome (produce_run G p)) as [df|];destruct (outcome (produce_run G q)) as [du|].
    all: apply cover_source;[exact HR|];
      constructor;[exact FP|constructor;[exact UP|]].
    + constructor;[|constructor].
      exact (proj1 (workers_covered base source (formation_budget G (Π A B))) n df f u du G HR).
    + constructor.
    + constructor.
    + constructor.
  - cbn [check] in HC;repeat rewrite andb_true_iff in HC.
    destruct HC as [[[[[[CP CQ] MP] MQ] CE] ES] ET];apply matchesb_correct in MP as [SP TP].
    apply cover_source;[exact HR|constructor;[|constructor]].
    apply IHP;[exact CP|rewrite SP;exact HR].
Qed.
End Source.

Corollary source_history_covered n (G : Ctx nat n) p : check G p=true ->
  covered G (subject p) (execution (produce_run G p)).
Proof. intro HC;apply produce_covered;[exact HC|apply source_located]. Qed.

Inductive occurs kind fs : history->Prop :=
| occurs_here cs : occurs kind fs (Call kind fs cs)
| occurs_child k gs cs h : In h cs -> occurs kind fs h -> occurs kind fs (Call k gs cs).
Theorem occurrence_covered k (G : Ctx nat k) src h kind fs :
  covered G src h -> occurs kind fs h -> located_record G src kind fs.
Proof.
  intros HC HO;induction HO.
  - inversion HC;assumption.
  - inversion HC as [k' gs' cs' HR HX];subst.
    apply IHHO;apply Forall_forall with (x:=h) in HX;assumption.
Qed.
Corollary source_record_covered n (G : Ctx nat n) p kind fs : check G p=true ->
  occurs kind fs (execution (produce_run G p)) -> located_record G (subject p) kind fs.
Proof. intros HC HO;eapply occurrence_covered;[apply source_history_covered,HC|exact HO]. Qed.

End ProducerHistoryCoverage.
Print Assumptions ProducerHistoryCoverage.produce_covered.
Print Assumptions ProducerHistoryCoverage.source_history_covered.
Print Assumptions ProducerHistoryCoverage.source_record_covered.
