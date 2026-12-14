(** A checked shared readback table with no supplied-script-size premise.
    Ignored weak-script payloads are pruned. Actual output serialization and
    saturation work have fixed tower-height overhead in the input profile;
    enumeration/validation work is not included in this bound. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds Rank Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationReadback PositiveNormalizationReductionProfile
  StandardReduction StandardReadback StandardWitnessBounds ReadbackScriptBounds
  NormalizedHornRules NormalizedHornCoverage NormalizedHornUniverse
  NormalizedReadbackHornBounds NormalizedHornProgramBounds
  FiniteHornExecution FiniteHornTables ElementaryTowerEnvelopes.
Module NormalizedReadbackTableResources.
Import RankEstimate
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationReadback.PositiveNormalizationReadback
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  StandardReduction.StandardReduction StandardReadback.StandardReadback
  StandardWitnessBounds.StandardWitnessBounds
  ReadbackScriptBounds.ReadbackScriptBounds
  NormalizedHornRules.NormalizedHornRules NormalizedHornCoverage.NormalizedHornCoverage
  NormalizedHornUniverse.NormalizedHornUniverse
  NormalizedReadbackHornBounds.NormalizedReadbackHornBounds
  NormalizedHornProgramBounds.NormalizedHornProgramBounds
  ElementaryTowerEnvelopes.ElementaryTowerEnvelopes.

Definition field_budget R n H M:=budget R (n+(8*M)^(3^H)) M.
Definition table R n H M:=FiniteHornExecution.run (program (universe (field_budget R n H M))).
Definition total F:=F+1+(2*label_bound F+4)*(9*code_limit F)^2+40*(9*code_limit F+1)^4.

Lemma pruned_script n (t u:Term nat n) d H M :
  Profile t H M -> readN t d=Some u ->
  code_size (encodeN (trim d))<=(8*M)^(3^H).
Proof.
  intros HP ER;destruct (proj1 readback_standard _ _ _ _ ER) as [p EP].
  pose proof (HP _ _ (standard_walk _ _ _ p)) as [HK HU];rewrite EP in HK.
  pose proof (profile_nodes _ _ _ _ HP) as HT.
  eapply Nat.le_trans;[exact (proj1 trimmed_size _ _ _ _ ER)|].
  eapply Nat.le_trans;[apply cap_mono,HK|].
  unfold cap;apply Nat.pow_le_mono_l;lia.
Qed.

Theorem accepted n (t u:Term nat n) d H M R :
  Profile t H M -> maxRankLiteral t<=R -> readN t d=Some u ->
  FiniteHornTables.accepts (program (universe (field_budget R n H M)))
    (FiniteHornTables.encode_table (fst (table R n H M)))
    (label (ReadNormal t (trim d) u))=true.
Proof.
  intros HP HR ER;apply bounded_complete.
  apply (proj1 readback_bound _ _ _ _ H M R (n+(8*M)^(3^H)));
    [rewrite (proj1 (proj1 trim_readback _ _ _));exact ER|exact HP|exact HR|].
  pose proof (pruned_script _ _ _ _ _ _ HP ER);lia.
Qed.

Theorem resources R n H M :
  field_budget R n H M+
    code_size (FiniteHornTables.encode_table (fst (table R n H M)))+
    snd (table R n H M)<=total (field_budget R n H M).
Proof.
  pose proof (table_code_bound (field_budget R n H M));
    pose proof (saturation_work (field_budget R n H M));unfold table,total;lia.
Qed.

Definition budget_expression:=Product (Constant 128)
  (Power (Sum (Sum (Sum (Input 0)
    (Sum (Input 1) (Power (Product (Constant 8) (Input 3)) (Power (Constant 3) (Input 2)))))
      (Input 3)) (Constant 1)) (Constant 2)).
Definition magnitude_expression e:=Product (Sum (Power (Constant 2) e) (Constant 3)) (Sum e (Constant 1)).
Definition fact_expression e:=Product (Constant 128) (Power (Sum (magnitude_expression e) (Constant 1)) (Constant 4)).
Definition label_expression e:=Power (Constant 2) (Sum (Product (Constant 6) (fact_expression e)) (Constant 1)).
Definition limit_expression e:=Power (Constant 2) (Sum (Product (Constant 6) e) (Constant 1)).
Definition weight_expression e:=Product (Constant 9) (limit_expression e).
Definition total_expression e:=Sum
  (Sum (Sum e (Constant 1)) (Product (Sum (Product (Constant 2) (label_expression e)) (Constant 4))
    (Power (weight_expression e) (Constant 2))))
  (Product (Constant 40) (Power (Sum (weight_expression e) (Constant 1)) (Constant 4))).

Theorem tower_resources R n H M h seed :
  128<=seed -> R<=tower h seed -> n<=tower h seed -> H<=tower h seed -> M<=tower h seed ->
  field_budget R n H M+
    code_size (FiniteHornTables.encode_table (fst (table R n H M)))+
    snd (table R n H M)<=tower (h+192) (seed+64).
Proof.
  intros HC HR Hn HH HM;eapply Nat.le_trans;[apply resources|].
  pose (v:=fun i=>match i with 0=>R|1=>n|2=>H|_=>M end).
  pose (e:=total_expression budget_expression).
  assert (HI:forall i,v i<=tower h seed) by (intros [|[|[|i]]];assumption).
  assert (HE:constants e<=seed).
  { eapply Nat.le_trans with (m:=128);[vm_compute;lia|exact HC]. }
  pose proof (expression_bound e h seed v HI HE) as HB.
  change (total (field_budget R n H M)<=tower (h+3*depth e) (seed+depth e)) in HB.
  eapply Nat.le_trans;[exact HB|].
  change (tower (h+3*depth e) (seed+depth e)<=tower (h+3*64) (seed+64)).
  apply envelope_mono;vm_compute;lia.
Qed.
End NormalizedReadbackTableResources.
Print Assumptions NormalizedReadbackTableResources.pruned_script.
Print Assumptions NormalizedReadbackTableResources.accepted.
Print Assumptions NormalizedReadbackTableResources.resources.
Print Assumptions NormalizedReadbackTableResources.tower_resources.
