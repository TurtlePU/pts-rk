(** Full recorded resources at the source producer's literal allowance.
    Original typing derives success at the actual formation grade; the proved
    stage overhead retains every original numerical field. The low-grade
    instances use concrete raw worker bounds, not resource hypotheses. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import StructuralCodes
 PositiveNormalizationCertificates PositiveNormalizationSerialization
 PositiveNormalizationStratified PositiveNormalizationSourceCoverage
 PositiveNormalizationSubstitutionBounds PositiveNormalizationSyntaxBounds
 PositiveNormalizationExecutionTrace PositiveNormalizationExecution
 PositiveNormalizationExecutionAccounting PositiveNormalizationExecutionEnvelope
 PositiveNormalizationCallBounds PositiveNormalizationFormationBounds
 PositiveNormalizationStageResources PositiveNormalizationBaseResourceBounds
 PositiveNormalizationNextResources PositiveNormalizationNextResourceBounds
 PositiveNormalizationSourceInput.

Module PositiveNormalizationFormationResources.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
 PositiveNormalizationSerialization.PositiveNormalizationSerialization
 PositiveNormalizationStratified.PositiveNormalizationStratified
 PositiveNormalizationSourceCoverage.PositiveNormalizationSourceCoverage
 PositiveNormalizationSubstitutionBounds.PositiveNormalizationSubstitutionBounds
 PositiveNormalizationSyntaxBounds.PositiveNormalizationSyntaxBounds
 PositiveNormalizationExecutionTrace.PositiveNormalizationExecutionTrace
 PositiveNormalizationExecution.PositiveNormalizationExecution
 PositiveNormalizationExecutionAccounting.PositiveNormalizationExecutionAccounting
 PositiveNormalizationExecutionEnvelope.PositiveNormalizationExecutionEnvelope
 PositiveNormalizationCallBounds.PositiveNormalizationCallBounds
 PositiveNormalizationFormationBounds.PositiveNormalizationFormationBounds
 PositiveNormalizationStageResources.PositiveNormalizationStageResources
 PositiveNormalizationBaseResourceBounds.PositiveNormalizationBaseResourceBounds
 PositiveNormalizationNextResources.PositiveNormalizationNextResources
 PositiveNormalizationNextResourceBounds.PositiveNormalizationNextResourceBounds
 PositiveNormalizationSourceInput.PositiveNormalizationSourceInput.

Theorem application_formation_resources r q n (G:Ctx nat n) f u A B df du :
 r<=q -> wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 r ->
 checkN f df=true -> checkN u du=true ->
 run_resource encodeN(apply_run q n df f u du)<=
 run_resource encodeN(apply_run r n df f u du)+
 (2*q+1)*main_calls(apply_run r n df f u du).
Proof.
 intros HR HG HF HU HP HCF HCU;apply agreement_resource_bound.
 - exact(application_formation_work r q n G f u A B df du HR HG HF HU HP HCF HCU).
 - apply workers_run_stages.
Qed.

Theorem substitution_formation_resources a q m n (G:Ctx nat(S m+n)) t T
 (u:Term nat n)d du :
 a<=q -> shrink G ⊢ squeeze G ⇐ 𝓤 a -> wf G -> G ⊢ t ⇐ T ->
 shrink G ⊢ u ⇐ squeeze G -> checkN t d=true -> checkN u du=true ->
 run_resource encodeN(substitute_run q m n d t u du)<=
 run_resource encodeN(substitute_run a m n d t u du)+
 (2*q+1)*main_calls(substitute_run a m n d t u du).
Proof.
 intros HA HD HG HT HU HCT HCU;apply agreement_resource_bound.
 - exact(substitution_formation_work a q m n G t T u d du HA HD HG HT HU HCT HCU).
 - apply workers_run_stages.
Qed.

Definition source_stage_overhead n (G:Ctx nat n)(P:Term nat n) :=
 2*(context_weight G+2*encodingSize P)+1.

Theorem source_application_resources r n (G:Ctx nat n) f u A B df du :
 wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 r ->
 checkN f df=true -> checkN u du=true ->
 run_resource encodeN(apply_run(formation_budget G(Π A B))n df f u du)<=
 run_resource encodeN(apply_run r n df f u du)+
 source_stage_overhead n G(Π A B)*main_calls(apply_run r n df f u du).
Proof.
 intros HG HF HU HP HCF HCU.
 pose proof(application_formation_resources r (formation_budget G(Π A B))n G f u A B df du
   (formation_budget_sound n G(Π A B)r HG HP)HG HF HU HP HCF HCU)as H.
 pose proof(formation_budget_weight n G(Π A B));unfold source_stage_overhead;nia.
Qed.

Lemma resource_and_history A(enc:A->code)(r:run A)R :
 run_resource enc r<=R -> run_resource enc r<=R /\
 code_size(encode_history(execution r))<6*R.
Proof. intro H;pose proof(encoded_resource_bound A enc r);split;lia. Qed.

Corollary source_application_grade_one_resources n (G:Ctx nat n) f u A B df du s :
 wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 1 ->
 checkN f df=true -> checkN u du=true ->
 inputs_bounded 1 0 n(encodingSize f)(normal_size df)(encodingSize u)(normal_size du)s ->
 let R:=base_resource_cap(normal_size df)s+source_stage_overhead n G(Π A B)*normal_size df in
 run_resource encodeN(apply_run(formation_budget G(Π A B))n df f u du)<=R /\
 code_size(encode_history(execution(apply_run(formation_budget G(Π A B))n df f u du)))<6*R.
Proof.
 intros HG HF HU HP HCF HCU HI;cbn zeta;apply resource_and_history.
 pose proof(source_application_resources 1 n G f u A B df du HG HF HU HP HCF HCU).
 destruct(application_one_resources df n f u du s HI).
 pose proof(application_one_calls df n f u du);nia.
Qed.

Corollary source_application_grade_two_resources n (G:Ctx nat n) f u A B df du s :
 wf G -> G ⊢ f ⇐ Π A B -> G ⊢ u ⇐ A -> G ⊢ Π A B ⇐ 𝓤 2 ->
 checkN f df=true -> checkN u du=true ->
 inputs_bounded 2 0 n(encodingSize f)(normal_size df)(encodingSize u)(normal_size du)s ->
 let R:=next_resource_cap s+source_stage_overhead n G(Π A B)*next_certificate_cap s in
 run_resource encodeN(apply_run(formation_budget G(Π A B))n df f u du)<=R /\
 code_size(encode_history(execution(apply_run(formation_budget G(Π A B))n df f u du)))<6*R.
Proof.
 intros HG HF HU HP HCF HCU HI;cbn zeta;apply resource_and_history.
 pose proof(source_application_resources 2 n G f u A B df du HG HF HU HP HCF HCU).
 destruct(application_two_resources df n f u du s HI).
 pose proof(application_two_calls df n f u du)as HC.
 assert(HCap:(4*normal_size du)^normal_size df<=next_certificate_cap s).
 { apply next_certificate_bound;unfold inputs_bounded in HI;tauto. }
 nia.
Qed.

End PositiveNormalizationFormationResources.
Print Assumptions PositiveNormalizationFormationResources.application_formation_resources.
Print Assumptions PositiveNormalizationFormationResources.substitution_formation_resources.
Print Assumptions PositiveNormalizationFormationResources.source_application_resources.
Print Assumptions PositiveNormalizationFormationResources.source_application_grade_one_resources.
Print Assumptions PositiveNormalizationFormationResources.source_application_grade_two_resources.
