(** Analyse successful source calls at their ORIGINAL formation grade.
    The executable producer keeps its conservative syntax-derived allowance.
    Original typing and accepted independent certificates imply equality with
    the smaller-stage result. Low-grade output bounds therefore survive excess
    allowance. No runtime type evidence, new typing relation, absolute history bound,
    or internal resource-admission premise is introduced. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Ranks Preservation.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationStratified PositiveNormalizationSourceCoverage
  PositiveNormalizationSubstitutionBounds PositiveNormalizationOutputBounds
  PositiveNormalizationSubstitutionOutput PositiveNormalizationApplicationOutput
  PositiveNormalizationStageStability PositiveNormalizationExecution
  PositiveNormalizationStageWork PositiveNormalizationCallBounds.

Module PositiveNormalizationFormationBounds.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationStratified.PositiveNormalizationStratified
  PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage
  PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
  PositiveNormalizationOutputBounds.PositiveNormalizationOutputBounds
  PositiveNormalizationSubstitutionOutput.PositiveNormalizationSubstitutionOutput
  PositiveNormalizationApplicationOutput.PositiveNormalizationApplicationOutput
  PositiveNormalizationStageStability.PositiveNormalizationStageStability
  PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
  PositiveNormalizationExecution.PositiveNormalizationExecution
  PositiveNormalizationStageWork.PositiveNormalizationStageWork
  PositiveNormalizationCallBounds.PositiveNormalizationCallBounds.

Theorem application_formation_result r q n (G:Ctx nat n) f u A B df du :
 r<=q -> wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 r ->
 checkN f df=true -> checkN u du=true ->
 apply_at q n df f u du=apply_at r n df f u du.
Proof.
 intros HR HG HF HU HP HCF HCU.
 destruct(apply_at_succeeds r n G f u A B df du r (Nat.le_refl r)
   HG HF HU HP HCF HCU)as[d[ED HC]].
 rewrite ED;exact(application_stage_stable r q HR n df f u du d ED).
Qed.

Theorem source_application_formation_result r n (G:Ctx nat n) f u A B df du :
 wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 r ->
 checkN f df=true -> checkN u du=true ->
 apply_at(formation_budget G (Π A B))n df f u du=apply_at r n df f u du.
Proof.
 intros HG HF HU HP HCF HCU;eapply application_formation_result;try eassumption.
 now apply formation_budget_sound.
Qed.

Theorem substitution_formation_result a q m n (G:Ctx nat(S m+n)) t T
 (u:Term nat n) d du :
 a<=q -> shrink G ⊢ squeeze G ⇐ 𝓤 a -> wf G -> G ⊢ t ⇐ T ->
 shrink G ⊢ u ⇐ squeeze G -> checkN t d=true -> checkN u du=true ->
 substitute_at q m n d t u du=substitute_at a m n d t u du.
Proof.
 intros HA HD HG HT HU HCT HCU.
 destruct(substitute_at_succeeds a d m n t G T u du a (Nat.le_refl a)
   HD HG HT HU HCT HCU)as[out[EO HC]].
 rewrite EO;exact(substitution_stage_stable a q HA m n d t u du out EO).
Qed.

(** The complete worker trace agrees after deleting only numerical stage
    fields. Calls and declared primitive charges therefore transfer as well. *)
Theorem application_formation_work r q n (G:Ctx nat n) f u A B df du :
 r<=q -> wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 r ->
 checkN f df=true -> checkN u du=true ->
 RunAgreement(apply_run r n df f u du)(apply_run q n df f u du).
Proof.
 intros HR HG HF HU HP HCF HCU.
 destruct(apply_at_succeeds r n G f u A B df du r (Nat.le_refl r)
   HG HF HU HP HCF HCU)as[d[ED HC]].
 apply(proj1(workers_stage_work r q HR)n df f u du d).
 now rewrite apply_run_erasure.
Qed.

Corollary source_application_formation_work r n (G:Ctx nat n) f u A B df du :
 wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 r ->
 checkN f df=true -> checkN u du=true ->
 RunAgreement(apply_run r n df f u du)
   (apply_run(formation_budget G (Π A B))n df f u du).
Proof.
 intros HG HF HU HP HCF HCU;eapply application_formation_work;try eassumption.
 now apply formation_budget_sound.
Qed.

Theorem substitution_formation_work a q m n (G:Ctx nat(S m+n)) t T
 (u:Term nat n) d du :
 a<=q -> shrink G ⊢ squeeze G ⇐ 𝓤 a -> wf G -> G ⊢ t ⇐ T ->
 shrink G ⊢ u ⇐ squeeze G -> checkN t d=true -> checkN u du=true ->
 RunAgreement(substitute_run a m n d t u du)(substitute_run q m n d t u du).
Proof.
 intros HA HD HG HT HU HCT HCU.
 destruct(substitute_at_succeeds a d m n t G T u du a (Nat.le_refl a)
   HD HG HT HU HCT HCU)as[out[EO HC]].
 apply(proj2(workers_stage_work a q HA)m n d t u du out).
 now rewrite substitute_run_erasure.
Qed.

Corollary application_grade_one_bound q n (G:Ctx nat n) f u A B df du :
 1<=q -> wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 1 ->
 checkN f df=true -> checkN u du=true ->
 result_size normal_size(apply_at q n df f u du)<=4*normal_size df*normal_size du.
Proof.
 intros HQ HG HF HU HP HCF HCU.
 rewrite(application_formation_result 1 q n G f u A B df du HQ HG HF HU HP HCF HCU).
 apply application_one_result_bound.
Qed.

Corollary application_grade_two_bound q n (G:Ctx nat n) f u A B df du :
 2<=q -> wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 2 ->
 checkN f df=true -> checkN u du=true ->
 result_size normal_size(apply_at q n df f u du)<=(4*normal_size du)^normal_size df.
Proof.
 intros HQ HG HF HU HP HCF HCU.
 rewrite(application_formation_result 2 q n G f u A B df du HQ HG HF HU HP HCF HCU).
 apply application_two_result_bound.
Qed.

Corollary substitution_grade_zero_bound q m n (G:Ctx nat(S m+n)) t T
 (u:Term nat n) d du :
 shrink G ⊢ squeeze G ⇐ 𝓤 0 -> wf G -> G ⊢ t ⇐ T ->
 shrink G ⊢ u ⇐ squeeze G -> checkN t d=true -> checkN u du=true ->
 result_size normal_size(substitute_at q m n d t u du)<=normal_size d*normal_size du.
Proof.
 intros HD HG HT HU HCT HCU.
 rewrite(substitution_formation_result 0 q m n G t T u d du
   (Nat.le_0_l q)HD HG HT HU HCT HCU).
 destruct(substitute_at 0 m n d t u du)as[out|]eqn:E;cbn[result_size];[|lia].
 exact(substitute_zero_certificate_bound m n d t u du out E).
Qed.

Corollary substitution_grade_one_bound q m n (G:Ctx nat(S m+n)) t T
 (u:Term nat n) d du :
 1<=q -> shrink G ⊢ squeeze G ⇐ 𝓤 1 -> wf G -> G ⊢ t ⇐ T ->
 shrink G ⊢ u ⇐ squeeze G -> checkN t d=true -> checkN u du=true ->
 result_size normal_size(substitute_at q m n d t u du)<=(4*normal_size du)^normal_size d.
Proof.
 intros HQ HD HG HT HU HCT HCU.
 rewrite(substitution_formation_result 1 q m n G t T u d du HQ HD HG HT HU HCT HCU).
 apply substitution_one_result_bounds.
Qed.

Corollary application_grade_one_calls q n (G:Ctx nat n) f u A B df du :
 1<=q -> wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 1 ->
 checkN f df=true -> checkN u du=true ->
 main_calls(apply_run q n df f u du)<=normal_size df.
Proof.
 intros HQ HG HF HU HP HCF HCU.
 rewrite <-(agreement_calls _ _ _
   (application_formation_work 1 q n G f u A B df du HQ HG HF HU HP HCF HCU)).
 apply application_one_calls.
Qed.

Corollary application_grade_two_calls q n (G:Ctx nat n) f u A B df du :
 2<=q -> wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 2 ->
 checkN f df=true -> checkN u du=true ->
 main_calls(apply_run q n df f u du)<=(4*normal_size du)^normal_size df.
Proof.
 intros HQ HG HF HU HP HCF HCU.
 rewrite <-(agreement_calls _ _ _
   (application_formation_work 2 q n G f u A B df du HQ HG HF HU HP HCF HCU)).
 apply application_two_calls.
Qed.

Corollary substitution_grade_zero_calls q m n (G:Ctx nat(S m+n)) t T
 (u:Term nat n) d du :
 shrink G ⊢ squeeze G ⇐ 𝓤 0 -> wf G -> G ⊢ t ⇐ T ->
 shrink G ⊢ u ⇐ squeeze G -> checkN t d=true -> checkN u du=true ->
 main_calls(substitute_run q m n d t u du)<=normal_size d.
Proof.
 intros HD HG HT HU HCT HCU.
 rewrite <-(agreement_calls _ _ _
   (substitution_formation_work 0 q m n G t T u d du (Nat.le_0_l q)HD HG HT HU HCT HCU)).
 apply substitution_zero_calls.
Qed.

Corollary substitution_grade_one_calls q m n (G:Ctx nat(S m+n)) t T
 (u:Term nat n) d du :
 1<=q -> shrink G ⊢ squeeze G ⇐ 𝓤 1 -> wf G -> G ⊢ t ⇐ T ->
 shrink G ⊢ u ⇐ squeeze G -> checkN t d=true -> checkN u du=true ->
 main_calls(substitute_run q m n d t u du)<=(4*normal_size du)^normal_size d.
Proof.
 intros HQ HD HG HT HU HCT HCU.
 rewrite <-(agreement_calls _ _ _
   (substitution_formation_work 1 q m n G t T u d du HQ HD HG HT HU HCT HCU)).
 apply substitution_one_calls.
Qed.

End PositiveNormalizationFormationBounds.
Print Assumptions PositiveNormalizationFormationBounds.application_formation_result.
Print Assumptions PositiveNormalizationFormationBounds.source_application_formation_result.
Print Assumptions PositiveNormalizationFormationBounds.substitution_formation_result.
Print Assumptions PositiveNormalizationFormationBounds.application_grade_one_bound.
Print Assumptions PositiveNormalizationFormationBounds.application_grade_two_bound.
Print Assumptions PositiveNormalizationFormationBounds.substitution_grade_zero_bound.
Print Assumptions PositiveNormalizationFormationBounds.substitution_grade_one_bound.
Print Assumptions PositiveNormalizationFormationBounds.application_formation_work.
Print Assumptions PositiveNormalizationFormationBounds.source_application_formation_work.
Print Assumptions PositiveNormalizationFormationBounds.substitution_formation_work.
Print Assumptions PositiveNormalizationFormationBounds.application_grade_one_calls.
Print Assumptions PositiveNormalizationFormationBounds.application_grade_two_calls.
Print Assumptions PositiveNormalizationFormationBounds.substitution_grade_zero_calls.
Print Assumptions PositiveNormalizationFormationBounds.substitution_grade_one_calls.
