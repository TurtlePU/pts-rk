(** Reachability of the literal records in the existing worker histories.
    Every outcome, including failure, is covered. No normalization success or
    typing premise is used for the worker recursion. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization PositiveNormalizationStratified
  PositiveNormalizationSyntaxBounds PositiveNormalizationExecutionTrace PositiveNormalizationExecution
  PositiveNormalizationSourceExecution WorkerReachability.

Module WorkerHistoryCoverage.
Import NativeProofCodes.NativeProofCodes PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace PositiveNormalizationExecution.PositiveNormalizationExecution
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution WorkerReachability.WorkerReachability.

Section Source.
Context {k : nat} (base : Ctx nat k) (source : Term nat k).

Inductive located_record : call_kind->list code->Prop :=
| record_application stage n (G : Ctx nat n) f u d du out extra :
    located base source G (app f u) -> located_record AppCall
      (fields stage 0 n (encode_term f) d (encode_term u) du out extra)
| record_substitution kind stage m n (G : Ctx nat (S m+n)) t u d du out extra :
    kind<>AppCall -> cut_located base source m n G t u -> located_record kind
      (fields stage m n (encode_term t) d (encode_term u) du out extra)
| record_source n (G : Ctx nat n) p out extra : located base source G (subject p) ->
    located_record NormalCall (source_fields G p out extra).
Inductive covered : history->Prop :=
| cover kind fs cs : located_record kind fs -> Forall covered cs -> covered (Call kind fs cs).

Lemma cover_wrap A kind fs (out : option A) charge cs : located_record kind fs ->
  Forall (fun c=>covered (fst c)) cs -> covered (execution (wrap kind fs out charge cs)).
Proof.
  intros HR HC;constructor;[exact HR|];induction HC;cbn [map];constructor;assumption.
Qed.
Lemma cover_normal stage m n d t u du out charge cs extra G :
  cut_located base source m n G t u -> Forall (fun c=>covered (fst c)) cs ->
  covered (execution (normal_record stage m n d t u du out charge cs extra)).
Proof. intros HR;apply cover_wrap;apply record_substitution with (G:=G);[discriminate|exact HR]. Qed.
Lemma cover_atomic stage m n d t u du out charge cs extra G :
  cut_located base source m n G t u -> Forall (fun c=>covered (fst c)) cs ->
  covered (execution (atomic_record stage m n d t u du out charge cs extra)).
Proof. intros HR;apply cover_wrap;apply record_substitution with (G:=G);[discriminate|exact HR]. Qed.
Lemma cover_step stage m n d t u du out charge cs extra G :
  cut_located base source m n G t u -> Forall (fun c=>covered (fst c)) cs ->
  covered (execution (step_record stage m n d t u du out charge cs extra)).
Proof. intros HR;apply cover_wrap;apply record_substitution with (G:=G);[discriminate|exact HR]. Qed.
Lemma cover_app stage n d f u du out charge cs extra G :
  located base source G (app f u) -> Forall (fun c=>covered (fst c)) cs ->
  covered (execution (app_record stage n d f u du out charge cs extra)).
Proof. intros HR;apply cover_wrap;apply record_application with (G:=G);exact HR. Qed.
Lemma cover_source n G (p : Certificate n) out charge cs extra :
  located base source G (subject p) -> Forall (fun c=>covered (fst c)) cs ->
  covered (execution (source_frame G p out charge cs extra)).
Proof. intros HR;apply cover_wrap;apply record_source;exact HR. Qed.

Definition AppCovered (ap : AppRun) := forall n d f u du (G : Ctx nat n),
  located base source G (app f u) -> covered (execution (ap n d f u du)).
Definition SubCovered (sb : SubRun) := forall m n d t u du (G : Ctx nat (S m+n)),
  cut_located base source m n G t u -> covered (execution (sb m n d t u du)).

Theorem sub_histories stage ap : AppCovered ap ->
  (forall d m n t u du G,cut_located base source m n G t u ->
    covered (execution (@subN_run_with stage ap d m n t u du))) /\
  (forall d m n t u du G,cut_located base source m n G t u ->
    covered (execution (@subA_run_with stage ap d m n t u du))) /\
  (forall d m n t u du G,cut_located base source m n G t u ->
    covered (execution (@subW_run_with stage ap d m n t u du))).
Proof.
  intro AP;apply certificates_induction.
  - intros a IH m n t u du G HR;cbn [subN_run_with].
    apply cover_normal with (G:=G);[exact HR|].
    constructor;[eapply IH;exact HR|constructor].
  - intros da IHA db IHB m n t u du G HR;destruct t;cbn [subN_run_with];
      apply cover_normal with (G:=G);try exact HR;try constructor.
    + destruct (cut_lambda _ _ _ _ _ _ _ _ HR) as [HA HB];eapply IHA;exact HA.
    + constructor;[|constructor].
      destruct (cut_lambda _ _ _ _ _ _ _ _ HR) as [HA HB];eapply IHB;exact HB.
  - intros w IHW q IHQ m n t u du G HR;cbn [subN_run_with].
    pose proof (witness_target_costed_correct w _ t) as EV.
    destruct (witness_target_costed t w) as [[v|] c];cbn [fst] in EV;
      apply cover_normal with (G:=G);try exact HR;[|constructor].
    constructor;[eapply IHW;exact HR|constructor;[|constructor]].
    eapply IHQ;apply cut_expand with (t:=t) (w:=w);[exact HR|symmetry;exact EV].
  - intros m n t u du G HR;destruct t;cbn [subA_run_with].
    all: apply cover_atomic with (G:=G);[exact HR|constructor].
  - intros m n t u du G HR;destruct t;cbn [subA_run_with].
    all: apply cover_atomic with (G:=G);[exact HR|constructor].
  - intros da IHA db IHB m n t u du G HR;destruct t;cbn [subA_run_with];
      apply cover_atomic with (G:=G);try exact HR;try constructor.
    + destruct (cut_product _ _ _ _ _ _ _ _ HR) as [HA HB];eapply IHA;exact HA.
    + constructor;[|constructor].
      destruct (cut_product _ _ _ _ _ _ _ _ HR) as [HA HB];eapply IHB;exact HB.
  - intros df IHF dx IHX m n t u du G HR;destruct t;cbn [subA_run_with];
      try solve [apply cover_atomic with (G:=G);[exact HR|constructor]].
    destruct (cut_application _ _ _ _ _ _ _ _ HR) as [HF HX].
    pose proof (IHF _ _ _ _ du _ HF) as CF;pose proof (IHX _ _ _ _ du _ HX) as CX.
    destruct (outcome (subA_run_with stage ap df t1 u du)) as [[a|q]|];
      destruct (outcome (subN_run_with stage ap dx t2 u du)) as [v|];
      try solve [apply cover_atomic with (G:=G);[exact HR|];
        constructor;[exact CF|constructor;[exact CX|constructor]]].
    pose proof (subst_at_costed_correct m n t1 u) as EF.
    pose proof (subst_at_costed_correct m n t2 u) as EX.
    destruct (subst_at_costed m n t1 u) as [f' cf];destruct (subst_at_costed m n t2 u) as [x' cx].
    cbn [fst] in EF,EX;subst f' x'.
    apply cover_atomic with (G:=G);[exact HR|].
    constructor;[exact CF|constructor;[exact CX|constructor;[|constructor]]].
    apply AP with (G:=G ◁ⁱ u);exact (proj1 (proj2 HR)).
  - intros da IHA dx IHX m n t u du G HR;destruct t;cbn [subW_run_with];
      try solve [apply cover_step with (G:=G);[exact HR|constructor]].
    destruct t1;try solve [apply cover_step with (G:=G);[exact HR|constructor]].
    apply cover_step with (G:=G);[exact HR|].
    destruct (cut_application _ _ _ _ _ _ _ _ HR) as [HF HX].
    destruct (cut_lambda _ _ _ _ _ _ _ _ HF) as [HA HB].
    constructor;[eapply IHA;exact HA|constructor;[eapply IHX;exact HX|constructor]].
  - intros w IH m n t u du G HR;destruct t;cbn [subW_run_with];
      apply cover_step with (G:=G);try exact HR;try constructor.
    + destruct (cut_application _ _ _ _ _ _ _ _ HR) as [HF HX];eapply IH;exact HF.
    + constructor.
Qed.

Theorem app_histories stage sb : SubCovered sb -> AppCovered (app_run stage sb).
Proof.
  intros SB n d;revert n;induction d as [a|da IHA db IHB|w q IH];intros n f u du G HR;
    cbn [app_run app_run_with].
  - apply cover_app with (G:=G);[exact HR|constructor].
  - destruct f;apply cover_app with (G:=G);try exact HR;try constructor.
    + apply SB with (G:=G & f1);apply beta_cut,HR.
    + constructor.
  - pose proof (witness_target_costed_correct w _ f) as EV.
    destruct (witness_target_costed f w) as [[v|] c];cbn [fst] in EV;
      apply cover_app with (G:=G);try exact HR;[|constructor].
    constructor;[|constructor];apply IH with (G:=G).
    apply located_expand with (t:=app f u) (w:=WFunction w);[exact HR|].
    cbn [witness_target];rewrite <-EV;reflexivity.
Qed.
Theorem workers_covered stage : AppCovered (apply_run stage) /\ SubCovered (substitute_run stage).
Proof.
  induction stage as [|stage [AP SB]].
  - assert (AR : AppCovered reject_run).
    { intros n d f u du G HR;apply cover_app with (G:=G);[exact HR|constructor]. }
    split;[exact AR|].
    intros m n d t u du G HR;exact (proj1 (sub_histories 0 reject_run AR) d m n t u du G HR).
  - assert (AR : AppCovered (apply_run (S stage))).
    { change (AppCovered (app_run (S stage) (substitute_run stage)));apply app_histories,SB. }
    split;[exact AR|].
    intros m n d t u du G HR;exact (proj1 (sub_histories (S stage) (apply_run (S stage)) AR) d m n t u du G HR).
Qed.

End Source.
End WorkerHistoryCoverage.
Print Assumptions WorkerHistoryCoverage.sub_histories.
Print Assumptions WorkerHistoryCoverage.app_histories.
Print Assumptions WorkerHistoryCoverage.workers_covered.
