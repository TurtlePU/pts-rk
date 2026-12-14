(** Complete construction and checking costs of the common auxiliary table.
    Enumeration, failed decoding, all guards, ground labels, saturation and
    emitted-code construction are measured, not supplied as primitive work. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes FiniteHornClosure FiniteHornExecution
  FiniteHornTables FiniteHornTableExecution NormalizedHornRules NormalizedHornUniverse
  NormalizedHornProgramBounds NormalizedProgramExecution.
Module NormalizedTableConstruction.
Import ListNotations FiniteHornClosure.FiniteHornClosure FiniteHornExecution.FiniteHornExecution
  FiniteHornTables.FiniteHornTables NormalizedHornRules.NormalizedHornRules
  NormalizedHornUniverse.NormalizedHornUniverse NormalizedHornProgramBounds.NormalizedHornProgramBounds.
Lemma emitted_bounds rs H : Forall (rule_bounded H) rs->
  Forall (rule_bounded H) (fst (run rs)) /\ weight (fst (run rs))<=weight rs^2 /\
  length (fst (run rs))<=weight rs.
Proof.
  intro HR;pose proof (table_rules _ _ (run_table rs)) as HI.
  pose proof (included_weight _ _ HI) as HW.
  pose proof (proj2 (run_size rs)) as HL;pose proof (length_weight rs) as HH.
  split;[apply Forall_forall;intros r E;apply (proj1 (Forall_forall _ _) HR),HI,E|].
  cbn [Nat.pow];split;nia.
Qed.
Definition build F : (list rule*code)*nat:=
  let p:=NormalizedProgramExecution.construct F in let t:=run (fst p) in
  let c:=FiniteHornTableExecution.table_encode (fst t) in
  ((fst p,fst c),3+snd p+snd t+snd c).
Theorem build_value F : fst (build F)=
  (program (universe F),encode_table (fst (run (program (universe F))))).
Proof. unfold build;cbn [fst];rewrite FiniteHornTableExecution.table_encode_value,
  NormalizedProgramExecution.construct_value;reflexivity. Qed.
Definition build_budget F:=4+NormalizedProgramExecution.construction_budget F+
  40*(9*code_limit F+1)^4+16*(label_bound F+1)*(9*code_limit F)^2.
Theorem build_work F : snd (build F)<=build_budget F.
Proof.
  pose proof (NormalizedProgramExecution.construct_work F) as HP.
  pose proof (saturation_work F) as HS.
  destruct (emitted_bounds _ _ (universe_program_fields F)) as [HR [HW HL]].
  pose proof (FiniteHornTableExecution.table_encode_work _ _ HR) as HE.
  pose proof (universe_program_weight F) as HU.
  assert (HQ:weight (program (universe F))^2<=(9*code_limit F)^2)
    by (apply Nat.pow_le_mono_l;lia).
  unfold build;cbn [snd];rewrite NormalizedProgramExecution.construct_value.
  unfold build_budget;nia.
Qed.
Definition code_budget F:=1+(2*label_bound F+4)*(9*code_limit F)^2.
Definition check_budget F:=8+64*code_budget F+
  16*(9*code_limit F)^2*(2*(9*code_limit F)+1)+3*(9*code_limit F).
Theorem check_work F x : snd (FiniteHornTableExecution.accepts_run
  (fst (fst (build F))) (snd (fst (build F))) x)<=check_budget F.
Proof.
  rewrite build_value;cbn [fst snd].
  pose proof (FiniteHornTableExecution.emitted_check_work (program (universe F))
    (fst (run (program (universe F)))) x) as HC.
  pose proof (table_code_bound F) as HS.
  destruct (emitted_bounds _ _ (universe_program_fields F)) as [_ [HW HL]].
  pose proof (universe_program_weight F) as HU.
  pose proof (length_weight (program (universe F))) as HP.
  assert (HQ:weight (program (universe F))^2<=(9*code_limit F)^2)
    by (apply Nat.pow_le_mono_l;lia).
  eapply Nat.le_trans;[exact HC|].
  unfold check_budget,code_budget.
  assert (HM:16*weight (fst (run (program (universe F))))*
    (length (program (universe F))+length (fst (run (program (universe F))))+1)<=
    16*(9*code_limit F)^2*(2*(9*code_limit F)+1))
    by (apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l;lia|lia]).
  lia.
Qed.
Theorem check_value F x : fst (FiniteHornTableExecution.accepts_run
  (fst (fst (build F))) (snd (fst (build F))) x)=true <-> derived (program (universe F)) x.
Proof. rewrite build_value;cbn [fst snd];rewrite FiniteHornTableExecution.accepts_value;apply emitted_exact. Qed.
Definition total F:=F+code_budget F+build_budget F+check_budget F.
Theorem all_work F x : F+code_size (snd (fst (build F)))+snd (build F)+
  snd (FiniteHornTableExecution.accepts_run (fst (fst (build F))) (snd (fst (build F))) x)<=total F.
Proof.
  pose proof (build_work F);pose proof (check_work F x);pose proof (table_code_bound F).
  assert (HC:code_size (snd (fst (build F)))<=code_budget F)
    by (rewrite build_value;cbn [snd];exact H1).
  unfold total;lia.
Qed.
End NormalizedTableConstruction.
Print Assumptions NormalizedTableConstruction.build_value.
Print Assumptions NormalizedTableConstruction.build_work.
Print Assumptions NormalizedTableConstruction.check_work.
Print Assumptions NormalizedTableConstruction.check_value.
Print Assumptions NormalizedTableConstruction.all_work.
