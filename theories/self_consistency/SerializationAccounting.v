(** Compositional cost refinement for the literal history frames. Encoded
    values and call trees are preserved; numeric and field construction work
    is added to primitive charges and bounded by the existing stored volume. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationExecutionTrace PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecution StructuralSerializationExecution CertificateSerializationExecution.
Module SerializationAccounting.
Import ListNotations PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecution.PositiveNormalizationExecution
  StructuralSerializationExecution.StructuralSerializationExecution
  CertificateSerializationExecution.CertificateSerializationExecution.

Definition factor F:=field_budget F+1.
Lemma context_measured n (G:Ctx nat n) : measured
  (ContextLookupCodes.encode_ctx G) (StructuralSerializationExecution.context_run G).
Proof. split;[apply StructuralSerializationExecution.context_value|].
  intros F H;pose proof (StructuralSerializationExecution.context_field n G F H);
    pose proof (positive (ContextLookupCodes.encode_ctx G));nia. Qed.
Lemma normal_measured d : measured (encodeN d) (normal_run d).
Proof. split;[apply script_values|];intros F H;rewrite (proj1 script_work);
  pose proof (budget_positive F);nia. Qed.
Lemma atomic_measured d : measured (encodeA d) (atomic_run d).
Proof. split;[apply script_values|];intros F H;rewrite (proj1 (proj2 script_work));
  pose proof (budget_positive F);nia. Qed.
Lemma weak_measured d : measured (encodeW d) (weak_run d).
Proof. split;[apply script_values|];intros F H;rewrite (proj2 (proj2 script_work));
  pose proof (budget_positive F);nia. Qed.
Definition optional_run {A} (enc:A->code*nat) (o:option A) :=match o with
  | None=>atom GEmpty |Some a=>unary GExtend (enc a) end.
Lemma optional_measured A enc run (o:option A) :
  (forall x,measured (enc x) (run x))->measured (optional enc o) (optional_run run o).
Proof. intro H;destruct o;cbn [optional optional_run unary];
  repeat first [apply pair_measured|apply atom_measured|apply H]. Qed.
Definition atomic_output_run o:=match o with
  | inl a=>unary CVar (atomic_run a)|inr d=>unary CConversion (normal_run d) end.
Lemma atomic_output_measured o : measured (encode_atomic o) (atomic_output_run o).
Proof. destruct o;cbn [encode_atomic atomic_output_run unary];
  repeat first [apply pair_measured|apply atom_measured|apply atomic_measured|apply normal_measured]. Qed.

Definition field_work (es:list (code*nat)):=fold_right (fun e z=>1+snd e+z) 0 es.
Lemma fields_value fs es : Forall2 measured fs es->map fst es=fs.
Proof. intro H;induction H;cbn [map];[reflexivity|];destruct H;congruence. Qed.
Theorem fields_work fs es : Forall2 measured fs es->forall F,fields_volume fs<=F->
  field_work es<=factor F*fields_volume fs.
Proof.
  intro H;induction H as [|c e cs es [EV EW] HT IH];intros F HF;
    cbn [fields_volume field_work fold_right] in HF|-*;[lia|].
  specialize (EW F ltac:(lia));specialize (IH F ltac:(unfold fields_volume;lia)).
  pose proof (positive c);unfold factor,fields_volume,field_work in *;nia.
Qed.
Definition children_volume (cs:list (history*nat)):=fold_right (fun hc z=>history_volume (fst hc)+z) 0 cs.
Definition children_charge (cs:list (history*nat)):=fold_right (fun hc z=>snd hc+z) 0 cs.
Definition child_refined (x y:history*nat):=fst y=fst x /\ forall F,
  history_volume (fst x)<=F->snd y<=snd x+factor F*history_volume (fst x).
Definition refined {A} (x y:run A):=outcome y=outcome x /\ child_refined (child x) (child y).
Lemma refined_out A (x y:run A) : refined x y->outcome y=outcome x.
Proof. intros [H _];exact H. Qed.
Lemma refined_child A (x y:run A) : refined x y->child_refined (child x) (child y).
Proof. intros [_ H];exact H. Qed.
Lemma children_value cs ds : Forall2 child_refined cs ds->map fst ds=map fst cs.
Proof. intro H;induction H;cbn [map];[reflexivity|];destruct H;congruence. Qed.
Lemma children_work cs ds : Forall2 child_refined cs ds->forall F,children_volume cs<=F->
  children_charge ds<=children_charge cs+factor F*children_volume cs.
Proof.
  intro H;induction H as [|c e cs es [EV EW] HT IH];intros F HF;
    cbn [children_volume children_charge fold_right] in HF|-*;[lia|].
  specialize (EW F ltac:(lia));specialize (IH F ltac:(unfold children_volume;lia)).
  unfold children_volume,children_charge in IH;nia.
Qed.
Lemma wrap_volume A k fs (out:option A) local cs :
  field_volume (wrap k fs out local cs)=fields_volume fs+children_volume cs.
Proof. unfold field_volume,wrap;cbn [execution history_volume];
  unfold fields_volume,children_volume;induction cs as [|[h c] cs IH];cbn [map fst fold_right] in *;lia. Qed.
Definition frame {A} k es (out:option A) local cs :=
  wrap k (map fst es) out (local+field_work es) cs.
Theorem frame_refined A k fs es (out:option A) local cs ds :
  Forall2 measured fs es->Forall2 child_refined cs ds ->
  refined (wrap k fs out local cs) (frame k es out local ds).
Proof.
  intros HF HC;split;[reflexivity|];split.
  - cbn [child fst frame wrap execution];rewrite (fields_value _ _ HF),(children_value _ _ HC);reflexivity.
  - intros F HV;change (field_volume (wrap k fs out local cs)<=F) in HV.
    rewrite wrap_volume in HV.
    pose proof (fields_work fs es HF F ltac:(lia)) as HW.
    pose proof (children_work cs ds HC F ltac:(lia)) as CW.
    change (local+field_work es+children_charge ds<=local+children_charge cs+
      factor F*field_volume (wrap k fs out local cs)).
    rewrite wrap_volume;nia.
Qed.
End SerializationAccounting.
Print Assumptions SerializationAccounting.fields_work.
Print Assumptions SerializationAccounting.children_work.
Print Assumptions SerializationAccounting.frame_refined.
