(** The complete auxiliary-table work has fixed tower overhead in its field
    budget, hence polynomial height in the ORIGINAL binary source length. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes FiniteHornTableExecution
  NormalizedHornRules NormalizedHornUniverse NormalizedHornProgramBounds
  NormalizedUniverseExecution NormalizedRuleExecution NormalizedFactExecution
  NormalizedProgramExecution NormalizedTableConstruction NormalizedReadbackTableResources
  NormalizedAssemblyBounds NormalizedProducerFieldBounds NormalizedSourceReductBounds
  NormalizedProducerTables ElementaryTowerEnvelopes.
Module NormalizedConstructionBounds.
Import ElementaryTowerEnvelopes.ElementaryTowerEnvelopes
  NormalizedReadbackTableResources.NormalizedReadbackTableResources
  NormalizedAssemblyBounds.NormalizedAssemblyBounds.
Definition label_work_expression e:=(Product (Product (Constant 128) (Constant 8)) (Power (Sum (Sum (magnitude_expression e) e) (Constant 2)) (Constant 2))).
Definition validation_expression e:=(Product (Constant 64) (Power (Sum (magnitude_expression e) (Constant 1)) (Constant 5))).
Definition ground_expression e:=(Sum (Sum (Product (Constant 128) (Power (Sum e (Constant 1)) (Constant 4))) (Constant 32)) (Product (Constant 9) (label_work_expression (fact_expression e)))).
Definition per_rule_expression e:=(Sum (Sum (Constant 4) (validation_expression e)) (ground_expression e)).
Definition candidate_expression e:=(Sum (Sum (Sum (Sum (Constant 32) (Product (Constant 2) (limit_expression e))) (Product (Constant 8) (Sum (Product (Constant 6) e) (Constant 1)))) (Product (Constant 64) (Power (Constant 4) (Sum (Product (Constant 6) e) (Constant 1))))) (Product (Product (Constant 128) (Constant 64)) (Power (Sum (Sum (Power (Constant 2) e) e) (Constant 2)) (Constant 3)))).
Definition construction_expression e:=(Sum (Constant 4) (Product (limit_expression e) (Sum (Sum (Constant 5) (candidate_expression e)) (per_rule_expression e)))).
Definition code_expression e:=(Sum (Constant 1) (Product (Sum (Product (Constant 2) (label_expression e)) (Constant 4)) (Power (weight_expression e) (Constant 2)))).
Definition build_expression e:=(Sum (Sum (Sum (Constant 4) (construction_expression e)) (Product (Constant 40) (Power (Sum (weight_expression e) (Constant 1)) (Constant 4)))) (Product (Product (Constant 16) (Sum (label_expression e) (Constant 1))) (Power (weight_expression e) (Constant 2)))).
Definition check_expression e:=(Sum (Sum (Sum (Constant 8) (Product (Constant 64) (code_expression e))) (Product (Product (Constant 16) (Power (weight_expression e) (Constant 2))) (Sum (Product (Constant 2) (weight_expression e)) (Constant 1)))) (Product (Constant 3) (weight_expression e))).
Definition full_expression e:=(Sum (Sum (Sum e (code_expression e)) (build_expression e)) (check_expression e)).
Lemma expression_value F : value (full_expression (Input 0)) (fun _=>F)=NormalizedTableConstruction.total F.
Proof. reflexivity. Qed.
Theorem total_cap F R h : F<=cap R h->NormalizedTableConstruction.total F<=cap R (h+512).
Proof.
  intro HF;assert (HC:constants (full_expression (Input 0))<=R+128).
  { eapply Nat.le_trans with (m:=128);[vm_compute;lia|lia]. }
  pose proof (cap_expression (full_expression (Input 0)) R h (fun _=>F) (fun _=>HF) HC) as H.
  rewrite expression_value in H.
  eapply Nat.le_trans;[exact H|];apply cap_mono.
  assert (HD:depth (full_expression (Input 0))<=128) by (vm_compute;lia);lia.
Qed.
Definition height L:=NormalizedProducerTables.height L+256.
Definition resource L:=tower (height L) 2.
Theorem height_polynomial L : height L=12*L*L+1323*L+1421.
Proof. unfold height;rewrite NormalizedProducerTables.height_polynomial;lia. Qed.
Theorem construction_total L : NormalizedTableConstruction.total (NormalizedProducerTables.code_budget L)<=resource L.
Proof.
  pose proof (total_cap _ _ _ (NormalizedProducerTables.code_cap L)) as H.
  eapply Nat.le_trans;[exact H|].
  unfold cap,resource,height,NormalizedProducerTables.height,NormalizedProducerTables.data_height.
  replace (NormalizedProducerFieldBounds.grade L+128) with
    (2+(NormalizedProducerFieldBounds.grade L+126)) by lia.
  eapply Nat.le_trans;[apply absorb_seed|apply tower_height_monotone;lia].
Qed.
Theorem all_work L x : let F:=NormalizedProducerTables.code_budget L in
  F+code_size (snd (fst (NormalizedTableConstruction.build F)))+
    snd (NormalizedTableConstruction.build F)+
    snd (FiniteHornTableExecution.accepts_run (fst (fst (NormalizedTableConstruction.build F)))
      (snd (fst (NormalizedTableConstruction.build F))) x)<=resource L.
Proof. intro F;eapply Nat.le_trans;[apply NormalizedTableConstruction.all_work|apply construction_total]. Qed.
End NormalizedConstructionBounds.
Print Assumptions NormalizedConstructionBounds.expression_value.
Print Assumptions NormalizedConstructionBounds.total_cap.
Print Assumptions NormalizedConstructionBounds.height_polynomial.
Print Assumptions NormalizedConstructionBounds.construction_total.
Print Assumptions NormalizedConstructionBounds.all_work.
