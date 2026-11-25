(** Reuse one constructed auxiliary table for an arbitrary finite batch.
    Query labels and every table check are measured, including failures.
    Accepted queries derive their own field-size bound from the actual program. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes FiniteHornClosure
  FiniteHornExecution FiniteHornTables FiniteHornTableExecution NormalizedHornRules
  NormalizedHornUniverse NormalizedHornProgramBounds NormalizedFactExecution
  NormalizedProgramExecution NormalizedTableConstruction.
Module NormalizedBatchExecution.
Import ListNotations FiniteHornClosure.FiniteHornClosure FiniteHornExecution.FiniteHornExecution
  FiniteHornTables.FiniteHornTables NormalizedHornRules.NormalizedHornRules
  NormalizedHornUniverse.NormalizedHornUniverse NormalizedHornProgramBounds.NormalizedHornProgramBounds.

Lemma accepted_fields F c j : accepts (program (universe F)) c (label j)=true ->
  code_size (encode_fact j)<=fact_bound F.
Proof.
  intro HA;apply accepts_sound in HA.
  apply <- run_exact in HA;unfold heads in HA;apply in_map_iff in HA as [r [ER HR]].
  apply (table_rules _ _ (run_table (program (universe F)))) in HR.
  unfold program in HR;apply in_map_iff in HR as [i [<- HI]].
  apply filter_In in HI as [HI HV];cbn [ground conclusion] in ER.
  apply label_injective in ER;subst j.
  exact (proj1 (instance_facts i F (universe_fields F i HI))).
Qed.
Definition query rs c j : bool*nat :=
  let x:=NormalizedFactExecution.label_run j in
  let a:=FiniteHornTableExecution.accepts_run rs c (fst x) in
  (fst a,2+snd x+snd a).
Theorem query_value rs c j : fst (query rs c j)=accepts rs c (label j).
Proof. unfold query;cbn [fst];rewrite FiniteHornTableExecution.accepts_value,
  NormalizedFactExecution.label_value;reflexivity. Qed.
Definition query_budget F:=2+NormalizedFactExecution.label_budget (fact_bound F)+
  NormalizedTableConstruction.check_budget F.
Theorem query_work F j : code_size (encode_fact j)<=fact_bound F ->
  snd (query (fst (fst (NormalizedTableConstruction.build F)))
    (snd (fst (NormalizedTableConstruction.build F))) j)<=query_budget F.
Proof.
  intro HF;pose proof (NormalizedFactExecution.label_work j _ HF) as HL.
  pose proof (NormalizedTableConstruction.check_work F
    (fst (NormalizedFactExecution.label_run j))) as HC.
  unfold query,query_budget;cbn [snd];lia.
Qed.
Fixpoint queries rs c js : bool*nat:=match js with
  | []=>(true,1)
  | j::js=>let a:=query rs c j in let b:=queries rs c js in
      (fst a && fst b,2+snd a+snd b) end.
Theorem queries_value rs c js : fst (queries rs c js)=forallb (fun j=>accepts rs c (label j)) js.
Proof. induction js;cbn [queries forallb fst];[reflexivity|rewrite query_value,IHjs;reflexivity]. Qed.
Theorem queries_work F js : Forall (fun j=>code_size (encode_fact j)<=fact_bound F) js ->
  snd (queries (fst (fst (NormalizedTableConstruction.build F)))
    (snd (fst (NormalizedTableConstruction.build F))) js)<=1+length js*(2+query_budget F).
Proof. intro H;induction H;cbn [queries snd length];[lia|];pose proof (query_work F x H);nia. Qed.
Definition batch F js : bool*nat:=let t:=NormalizedTableConstruction.build F in
  let q:=queries (fst (fst t)) (snd (fst t)) js in (fst q,2+snd t+snd q).
Theorem batch_value F js : fst (batch F js)=true <->
  Forall (fun j=>derived (program (universe F)) (label j)) js.
Proof.
  unfold batch;cbn [fst];rewrite queries_value,NormalizedTableConstruction.build_value;cbn [fst snd].
  rewrite forallb_forall,Forall_forall;split;intros H j HJ;apply emitted_exact,H,HJ.
Qed.
Definition budget F N:=3+NormalizedTableConstruction.build_budget F+N*(2+query_budget F).
Theorem batch_work F js : Forall (fun j=>code_size (encode_fact j)<=fact_bound F) js ->
  snd (batch F js)<=budget F (length js).
Proof. intro H;pose proof (queries_work F js H);pose proof (NormalizedTableConstruction.build_work F);
  unfold batch,budget;cbn [snd];lia. Qed.
Corollary accepted_batch_work F js : fst (batch F js)=true ->snd (batch F js)<=budget F (length js).
Proof.
  intro H;apply batch_work,Forall_forall;intros j HJ.
  apply batch_value in H;apply Forall_forall with (x:=j) in H;[|exact HJ].
  eapply accepted_fields;apply emitted_exact;exact H.
Qed.
End NormalizedBatchExecution.
Print Assumptions NormalizedBatchExecution.accepted_fields.
Print Assumptions NormalizedBatchExecution.query_value.
Print Assumptions NormalizedBatchExecution.query_work.
Print Assumptions NormalizedBatchExecution.batch_value.
Print Assumptions NormalizedBatchExecution.batch_work.
Print Assumptions NormalizedBatchExecution.accepted_batch_work.
