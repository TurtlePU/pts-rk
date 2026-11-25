(** The actual finite program: enumerate, validate, construct annotated
    conclusions/premises, and serialize every ground label. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes FiniteHornClosure
  NormalizedHornRules NormalizedHornUniverse NormalizedHornProgramBounds
  NormalizedUniverseExecution NormalizedRuleExecution NormalizedFactExecution.
Module NormalizedProgramExecution.
Import ListNotations NormalizedHornRules.NormalizedHornRules
  NormalizedHornUniverse.NormalizedHornUniverse.
Definition ground_run i : FiniteHornClosure.rule*nat:=
  let o:=NormalizedRuleExecution.output_run i in
  let ps:=NormalizedRuleExecution.inputs_run i in
  let a:=NormalizedFactExecution.label_run (fst o) in
  let b:=NormalizedFactExecution.labels_run (fst ps) in
  (FiniteHornClosure.Rule (fst a) (fst b),4+snd o+snd ps+snd a+snd b).
Theorem ground_value i : fst (ground_run i)=ground i.
Proof. unfold ground_run,ground;cbn [fst];rewrite NormalizedFactExecution.label_value,
  NormalizedFactExecution.labels_value,NormalizedRuleExecution.output_value,
  NormalizedRuleExecution.inputs_value;reflexivity. Qed.
Definition ground_budget F:=128*(F+1)^4+32+
  9*NormalizedFactExecution.label_budget (NormalizedHornProgramBounds.fact_bound F).
Theorem ground_work i F : code_size (encode_instance i)<=F->snd (ground_run i)<=ground_budget F.
Proof.
  intro HF;destruct (NormalizedHornProgramBounds.instance_facts i F HF) as [HO HP].
  pose proof (NormalizedRuleExecution.output_work i F HF) as HW.
  pose proof (NormalizedRuleExecution.inputs_work i F HF) as HI.
  pose proof (NormalizedFactExecution.label_work _ _ HO) as HL.
  pose proof (NormalizedFactExecution.labels_work _ _ HP) as HT.
  pose proof (NormalizedHornProgramBounds.arity i) as HA.
  unfold ground_run;cbn [snd];rewrite NormalizedRuleExecution.output_value,NormalizedRuleExecution.inputs_value.
  unfold ground_budget;set (B:=NormalizedFactExecution.label_budget (NormalizedHornProgramBounds.fact_bound F)) in *;
    cbn [Nat.pow] in *;nia.
Qed.
Fixpoint program_run xs : list FiniteHornClosure.rule*nat:=match xs with
  | []=>([],1)
  | i::xs=>let v:=NormalizedRuleExecution.valid_run i in
      let r:=program_run xs in
      if fst v then let g:=ground_run i in (fst g::fst r,3+snd v+snd g+snd r)
      else (fst r,2+snd v+snd r) end.
Theorem program_value xs : fst (program_run xs)=program xs.
Proof.
  induction xs;cbn [program_run program filter map fst];[reflexivity|].
  rewrite NormalizedRuleExecution.valid_value;destruct (valid a);cbn [fst];
    rewrite ?ground_value,IHxs;reflexivity.
Qed.
Definition per_rule F:=4+NormalizedRuleExecution.validation_budget F+ground_budget F.
Theorem program_work xs F : Forall (fun i=>code_size (encode_instance i)<=F) xs->
  snd (program_run xs)<=1+length xs*per_rule F.
Proof.
  intro H;induction H;cbn [program_run snd length];[lia|].
  pose proof (NormalizedRuleExecution.valid_work x F H) as HV.
  pose proof (ground_work x F H) as HG.
  destruct (fst (NormalizedRuleExecution.valid_run x));cbn [snd];unfold per_rule in *;nia.
Qed.
Definition construct F:=let u:=NormalizedUniverseExecution.universe_run F in
  let p:=program_run (fst u) in (fst p,2+snd u+snd p).
Theorem construct_value F : fst (construct F)=program (universe F).
Proof. unfold construct;cbn [fst];rewrite program_value,NormalizedUniverseExecution.universe_value;reflexivity. Qed.
Definition construction_budget F:=4+code_limit F*
  (5+NormalizedUniverseExecution.candidate_budget F+per_rule F).
Theorem construct_work F : snd (construct F)<=construction_budget F.
Proof.
  assert (HF:Forall (fun i=>code_size (encode_instance i)<=F) (universe F))
    by (apply Forall_forall;intros i H;apply universe_fields,H).
  pose proof (program_work _ F HF) as HP.
  pose proof (NormalizedUniverseExecution.universe_work F) as HU.
  pose proof (universe_count F) as HC.
  unfold construct;cbn [snd];rewrite NormalizedUniverseExecution.universe_value.
  unfold construction_budget;nia.
Qed.
End NormalizedProgramExecution.
Print Assumptions NormalizedProgramExecution.ground_value.
Print Assumptions NormalizedProgramExecution.ground_work.
Print Assumptions NormalizedProgramExecution.program_value.
Print Assumptions NormalizedProgramExecution.program_work.
Print Assumptions NormalizedProgramExecution.construct_value.
Print Assumptions NormalizedProgramExecution.construct_work.
