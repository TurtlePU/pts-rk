(** The original six-rule source producer with all field serializers
    measured. Values and literal histories agree for arbitrary certificates,
    including eager siblings, failed calls and retained conversion fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationSourceCoverage PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting PositiveNormalizationExecution PositiveNormalizationSourceExecution
  StructuralSerializationExecution CertificateSerializationExecution SerializationAccounting
  SerializedNormalizationFrames SerializedNormalizationExecution.
Module SerializedSourceExecution.
Import ListNotations NativeProofCodes.NativeProofCodes
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
  PositiveNormalizationExecution.PositiveNormalizationExecution
  PositiveNormalizationSourceExecution.PositiveNormalizationSourceExecution
  StructuralSerializationExecution.StructuralSerializationExecution
  CertificateSerializationExecution.CertificateSerializationExecution
  SerializationAccounting.SerializationAccounting
  SerializedNormalizationFrames.SerializedNormalizationFrames
  SerializedNormalizationExecution.SerializedNormalizationExecution.
Fixpoint produce_run {n}(G:Ctx nat n)(p:Certificate n){struct p}:run NCert :=
 match p in Certificate k return Ctx nat k->run NCert with
 | SortRule i=>fun G=>source_frame_run G(SortRule i)(Some(NAtomic ASort))0[][]
 | VariableRule i A=>fun G=>source_frame_run G(VariableRule i A)(Some(NAtomic AVar))0[][]
 | ProductRule A B a b p q=>fun G=>
     let x:=produce_run G p in let y:=produce_run(G & A)q in
     source_frame_run G(ProductRule A B a b p q)
       (pair_out(fun dp dq=>NAtomic(AProduct dp dq))(outcome x)(outcome y))
       0[child x;child y][]
 | AbstractionRule A t B r p q=>fun G=>
     let x:=produce_run G p in let y:=produce_run(G & A)q in
     source_frame_run G(AbstractionRule A t B r p q)
       (pair_out NLambda(outcome x)(outcome y))0[child x;child y][]
 | @ApplicationRule k f u A B p q=>fun G=>
     let x:=produce_run G p in let y:=produce_run G q in
     match outcome x,outcome y with
     | Some df,Some du=>
         let stage:=formation_budget G(Π A B)in
         let z:=apply_run stage k df f u du in
         source_frame_run G(ApplicationRule f u A B p q)(outcome z)
           (formation_charge G(Π A B))[child x;child y;child z][nat_run stage]
     | _,_=>source_frame_run G(ApplicationRule f u A B p q)None 0[child x;child y][]
     end
 | ConversionRule t A B r p q e=>fun G=>
     let x:=produce_run G p in
     source_frame_run G(ConversionRule t A B r p q e)(outcome x)0[child x][]
 end G.


Ltac finish_source := apply source_refined;
  repeat match goal with
  | |-Forall2 _ [] []=>constructor
  | |-Forall2 _ (_::_) (_::_)=>constructor end;
  try solve [apply refined_child;eauto];try apply nat_measured.
Theorem produce_refined n (p:Certificate n) : forall G,
  refined (PositiveNormalizationSourceExecution.produce_run G p) (produce_run G p).
Proof.
  induction p as [k i|k i A|k A B a b p IHp q IHq|
    k A t B r p IHp q IHq|k f u A B p IHp q IHq|
    k t A B r p IHp q IHq e];intro G;
    cbn [produce_run PositiveNormalizationSourceExecution.produce_run].
  - finish_source.
  - finish_source.
  - pose proof (IHp G) as H1;pose proof (IHq (G&A)) as H2.
    rewrite (refined_out _ _ _ H1),(refined_out _ _ _ H2);finish_source.
  - pose proof (IHp G) as H1;pose proof (IHq (G&A)) as H2.
    rewrite (refined_out _ _ _ H1),(refined_out _ _ _ H2);finish_source.
  - pose proof (IHp G) as H1;pose proof (IHq G) as H2.
    rewrite (refined_out _ _ _ H1),(refined_out _ _ _ H2).
    destruct (outcome (PositiveNormalizationSourceExecution.produce_run G p)) as [df|];
    destruct (outcome (PositiveNormalizationSourceExecution.produce_run G q)) as [du|];
      try solve [finish_source].
    pose proof (apply_refined (formation_budget G (Π A B)) k df f u du) as H3.
    rewrite (refined_out _ _ _ H3);finish_source.
  - pose proof (IHp G) as H;rewrite (refined_out _ _ _ H);finish_source.
Qed.
Corollary outcome_value n (G:Ctx nat n) (p:Certificate n) :
  outcome (produce_run G p)=PositiveNormalizationSourceCoverage.produce G p.
Proof. rewrite (refined_out _ _ _ (produce_refined n p G));apply produce_run_erasure. Qed.
Corollary history_value n (G:Ctx nat n) (p:Certificate n) :
  execution (produce_run G p)=execution (PositiveNormalizationSourceExecution.produce_run G p).
Proof. exact (proj1 (proj2 (produce_refined n p G))). Qed.
Theorem serialization_work n (G:Ctx nat n) (p:Certificate n) F :
  run_resource encodeN (PositiveNormalizationSourceExecution.produce_run G p)<=F ->
  main_calls (produce_run G p)+primitive_charge (produce_run G p)<=
    (factor F+1)*F.
Proof.
  intro H;pose proof (proj2 (proj2 (produce_refined n p G)) F) as HW.
  change (field_volume (PositiveNormalizationSourceExecution.produce_run G p)<=F ->
    primitive_charge (produce_run G p)<=primitive_charge (PositiveNormalizationSourceExecution.produce_run G p)+
      factor F*field_volume (PositiveNormalizationSourceExecution.produce_run G p)) in HW.
  assert (HF:field_volume (PositiveNormalizationSourceExecution.produce_run G p)<=F)
    by (unfold run_resource in H;lia).
  specialize (HW HF);unfold main_calls;rewrite history_value.
  unfold run_resource,main_calls in H;nia.
Qed.
End SerializedSourceExecution.
Print Assumptions SerializedSourceExecution.produce_refined.
Print Assumptions SerializedSourceExecution.outcome_value.
Print Assumptions SerializedSourceExecution.history_value.
Print Assumptions SerializedSourceExecution.serialization_work.
