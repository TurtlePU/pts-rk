(** External agreement for the ten-rule positive-check trace interface.
    The trace records literal terms, certificates, targets and Boolean answers;
    it permits a false sort/variable mismatch and propagates false answers.
    It is complete for successful positive checking, not for all failures or
    malformed raw fields. The beta-return theorem follows the actual partial
    worker after its lower-grade substitution call has returned successfully.
    It assumes neither original typing nor an accepted output certificate. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationStratified
  PositiveNormalizationPartialSoundness PositiveNormalizationSerialization
  PositiveNormalizationFrameCode.

Module PositiveNormalizationTraceAgreement.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates.
Import PositiveNormalizationStratified.PositiveNormalizationStratified.
Import PositiveNormalizationPartialSoundness.PositiveNormalizationPartialSoundness.
Import PositiveNormalizationSerialization.PositiveNormalizationSerialization.

Inductive NTrace : forall n, Term nat n -> NCert -> bool -> Prop :=
| TNAtomic n t a e : ATrace n t a e -> NTrace n t (NAtomic a) e
| TNLambda n A b da db ea eb :
    NTrace n A da ea -> NTrace (S n) b db eb ->
    NTrace n (lam A b) (NLambda da db) (ea && eb)
| TNExpand n t v w q ew eq :
    WTrace n t w v ew -> NTrace n v q eq ->
    NTrace n t (NExpand w q) (ew && eq)
with ATrace : forall n, Term nat n -> ACert -> bool -> Prop :=
| TASort n s : ATrace n (𝓤 s) ASort true
| TAVar n i : ATrace n (var i) AVar true
| TAProduct n A B da db ea eb :
    NTrace n A da ea -> NTrace (S n) B db eb ->
    ATrace n (Π A B) (AProduct da db) (ea && eb)
| TAApplication n f u df du ef eu :
    ATrace n f df ef -> NTrace n u du eu ->
    ATrace n (app f u) (AApplication df du) (ef && eu)
| TASortVariableMismatch n i : ATrace n (var i) ASort false
with WTrace : forall n, Term nat n -> WCert -> Term nat n -> bool -> Prop :=
| TWBeta n A b u da du ea eu :
    NTrace n A da ea -> NTrace n u du eu ->
    WTrace n (app (lam A b) u) (WBeta da du) (subst b u) (ea && eu)
| TWFunction n f u w v e :
    WTrace n f w v e ->
    WTrace n (app f u) (WFunction w) (app v u) e.

Scheme ntrace_induction := Induction for NTrace Sort Prop
with atrace_induction := Induction for ATrace Sort Prop
with wtrace_induction := Induction for WTrace Sort Prop.
Combined Scheme traces_induction from
  ntrace_induction, atrace_induction, wtrace_induction.

Theorem trace_checker_agreement :
  (forall n t d e, NTrace n t d e -> checkN t d=e) /\
  (forall n t a e, ATrace n t a e -> checkA t a=e) /\
  (forall n t w v e, WTrace n t w v e ->
    witness_target t w=Some v /\ checkW t w=e).
Proof.
  apply traces_induction.
  - intros; assumption.
  - intros n A b da db ea eb HA EHA HB EHB.
    cbn [checkN]; now rewrite EHA,EHB.
  - intros n t v w q ew eq HW [ET EW] HQ EQ.
    cbn [checkN]; now rewrite ET,EW,EQ.
  - intros; reflexivity.
  - intros; reflexivity.
  - intros n A B da db ea eb HA EHA HB EHB.
    cbn [checkA]; now rewrite EHA,EHB.
  - intros n f u df du ef eu HF EHF HU EHU.
    cbn [checkA]; now rewrite EHF,EHU.
  - intros; reflexivity.
  - intros n A b u da du ea eu HA EHA HU EHU.
    split; [reflexivity|]. cbn [checkW]; now rewrite EHA,EHU.
  - intros n f u w v e HW [ET EW].
    split; [cbn [witness_target]; now rewrite ET|exact EW].
Qed.

Corollary ntrace_agreement n t d e : NTrace n t d e -> checkN t d=e.
Proof. apply trace_checker_agreement. Qed.
Corollary atrace_agreement n t a e : ATrace n t a e -> checkA t a=e.
Proof. apply trace_checker_agreement. Qed.
Corollary wtrace_agreement n t w v e : WTrace n t w v e ->
  witness_target t w=Some v /\ checkW t w=e.
Proof. apply trace_checker_agreement. Qed.

Theorem accepted_trace_complete :
  (forall d n t, checkN t d=true -> NTrace n t d true) /\
  (forall a n t, checkA t a=true -> ATrace n t a true) /\
  (forall w n t, checkW t w=true -> exists v, WTrace n t w v true).
Proof.
  apply certificates_induction.
  - intros a IH n t HC. apply TNAtomic; now apply IH.
  - intros da IHA db IHB n t HC. destruct t; try discriminate.
    apply andb_true_iff in HC as [HA HB].
    change (NTrace n (lam t1 t2) (NLambda da db) (true && true)).
    constructor; [now apply IHA|now apply IHB].
  - intros w IHW q IHQ n t HC. cbn [checkN] in HC.
    destruct (witness_target t w) as [v|] eqn:ET; [|discriminate].
    apply andb_true_iff in HC as [HW HQ].
    destruct (IHW n t HW) as [v' HT].
    pose proof (proj1 (wtrace_agreement _ _ _ _ _ HT)) as ET'.
    rewrite ET in ET'; injection ET' as EV; subst v'.
    change (NTrace n t (NExpand w q) (true && true)).
    eapply TNExpand; [exact HT|now apply IHQ].
  - intros n t HC. destruct t; try discriminate. constructor.
  - intros n t HC. destruct t; try discriminate. constructor.
  - intros da IHA db IHB n t HC. destruct t; try discriminate.
    apply andb_true_iff in HC as [HA HB].
    change (ATrace n (Π t1 t2) (AProduct da db) (true && true)).
    constructor; [now apply IHA|now apply IHB].
  - intros df IHF du IHU n t HC. destruct t; try discriminate.
    apply andb_true_iff in HC as [HF HU].
    change (ATrace n (app t1 t2) (AApplication df du) (true && true)).
    constructor; [now apply IHF|now apply IHU].
  - intros da IHA du IHU n t HC. destruct t; try discriminate.
    destruct t1; try discriminate. apply andb_true_iff in HC as [HA HU].
    exists (subst t1_2 t2).
    change (WTrace n (app (lam t1_1 t1_2) t2) (WBeta da du)
      (subst t1_2 t2) (true && true)).
    constructor; [now apply IHA|now apply IHU].
  - intros w IH n t HC. destruct t; try discriminate.
    destruct (IH _ _ HC) as [v HT]. exists (app v t2); now constructor.
Qed.

Theorem raw_trace_agreement n tc dc t d e :
  decode_term tc n=Some t -> decodeN dc=Some d ->
  NTrace n t d e -> valid n tc dc=e.
Proof. intros HT HD H. unfold valid; rewrite HT,HD; now apply ntrace_agreement. Qed.
Corollary encoded_trace_agreement n t d e :
  NTrace n t d e -> valid n (encode_term t) (encodeN d)=e.
Proof. rewrite valid_encoding; apply ntrace_agreement. Qed.

Theorem beta_return_trace n A b u da du q ea eu eq :
  NTrace n A da ea -> NTrace n u du eu -> NTrace n (subst b u) q eq ->
  NTrace n (app (lam A b) u) (NExpand (WBeta da du) q) ((ea && eu) && eq).
Proof. intros HA HU HQ. eapply TNExpand; [now apply TWBeta|exact HQ]. Qed.

Theorem beta_return_code_agreement n A b u da du q ea eu eq :
  NTrace n A da ea -> NTrace n u du eu -> NTrace n (subst b u) q eq ->
  valid n (encode_term (app (lam A b) u))
    (PositiveNormalizationFrameCode.output_code (encodeN da) (encodeN du) (encodeN q))
    = ((ea && eu) && eq).
Proof. intros HA HU HQ. rewrite PositiveNormalizationFrameCode.output_certificate.
  apply encoded_trace_agreement; now apply beta_return_trace. Qed.

Theorem beta_return_actual k n A b u da db du q :
  checkN A da=true -> checkN b db=true -> checkN u du=true ->
  substitute_at k 0 n db b u du=Some q ->
  apply_at (S k) n (NLambda da db) (lam A b) u du =
      Some (NExpand (WBeta da du) q) /\
  NTrace n (app (lam A b) u) (NExpand (WBeta da du) q) true /\
  valid n (encode_term (app (lam A b) u))
    (PositiveNormalizationFrameCode.output_code (encodeN da) (encodeN du) (encodeN q))=true.
Proof.
  intros HA HB HU HS.
  assert (HQ:checkN (subst b u) q=true).
  { exact (substitute_at_safe k db 0 n b u du q HB HU HS). }
  assert (HT:NTrace n (app (lam A b) u) (NExpand (WBeta da du) q) true).
  { change (NTrace n (app (lam A b) u) (NExpand (WBeta da du) q)
      ((true && true) && true)).
    apply beta_return_trace; now apply (proj1 accepted_trace_complete). }
  split.
  - change (option_map (fun q => NExpand (WBeta da du) q)
      (substitute_at k 0 n db b u du) = Some (NExpand (WBeta da du) q)).
    now rewrite HS.
  - split; [exact HT|]. rewrite PositiveNormalizationFrameCode.output_certificate.
    now apply encoded_trace_agreement.
Qed.

End PositiveNormalizationTraceAgreement.
Print Assumptions PositiveNormalizationTraceAgreement.trace_checker_agreement.
Print Assumptions PositiveNormalizationTraceAgreement.accepted_trace_complete.
Print Assumptions PositiveNormalizationTraceAgreement.raw_trace_agreement.
Print Assumptions PositiveNormalizationTraceAgreement.beta_return_code_agreement.
Print Assumptions PositiveNormalizationTraceAgreement.beta_return_actual.
