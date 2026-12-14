(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticMultiplicationOrder.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesProgram.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportProjection
 ArithmeticReadbackSupportEnvironment ArithmeticReadbackRecoveryBounds ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup ArithmeticReplacementCodeSetup ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticRawReplacementProgram ArithmeticWeakTargetNodesSyntax ArithmeticTermNodesBounds ArithmeticUniformRawReplacement ArithmeticRecoveredRawWeak ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree ArithmeticReadbackSupportAssembly ArithmeticReadbackMassResources ArithmeticNumericEnvelopes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesProgram ArithmeticReadbackRecursionFuel.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackSetup ArithmeticNaturalTotality ArithmeticReadbackFunctionSyntax ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackData ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticCertificateMassPositive ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticReadbackMassConstructors ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRanges ArithmeticNormalizedInversion ArithmeticCertificateMassViews ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticFactTransport ArithmeticTreeDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackCountReserve ArithmeticReadbackStepReserve
 ArithmeticWeakTargetCodeSetup ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticWeakTargetCodeEnvelope ArithmeticJointReadbackAtomic ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackUpdates ArithmeticEnvironmentNodesMonotone
 ArithmeticUniformRawTransfer ArithmeticReplacementCodeEnvelope ArithmeticReplacementCodeSyntax
 ArithmeticReplacementCodeReserves ArithmeticShiftNodesSyntax ArithmeticReplacementNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRaw ArithmeticUniformRawWeak
 ArithmeticUniformRawWeakSyntax ArithmeticCountedModelSyntax ArithmeticNumeralDeductions ArithmeticCertificateMassBinaryView.
Module ArithmeticJointReadbackExpansion.
Import ArithmeticPrefixRules.ArithmeticPrefixRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup.
Import ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree.
Import ArithmeticJointReadbackData.ArithmeticJointReadbackData.

Import ArithmeticJointReadbackResources.ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.ArithmeticJointReadbackSyntax.
Import ArithmeticJointReadbackRanges.ArithmeticJointReadbackRanges.

Import ArithmeticJointReadbackUpdates.ArithmeticJointReadbackUpdates.

Import ArithmeticJointReadbackRaw.ArithmeticJointReadbackRaw.

Definition twice a:=Add a a.
Definition count_after a:=twice (twice a).
Definition code_after P a e:=raw_exponent P (twice a) (weak_exponent P a e).
Lemma code_after_rename P a e rho : rename_term rho (code_after P a e)=code_after
 (rename_parameters rho P) (rename_term rho a) (rename_term rho e).
Proof. reflexivity. Qed.
Definition two_edges G h b (HB:derives G (Le (ArithmeticReadbackRecursionFuel.spend h) b)) :
 derives G (Le (Succ (Succ h)) b).
Proof.
 eapply transitive;[|exact HB].
 eapply left_equality.
 - eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor].
   eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor].
   apply arithmetic,addition_zero.
 - eapply right_equality;[apply ArithmeticAdditionOrder.commutative|].
   apply ArithmeticAdditionOrder.right_monotone.
   change (derives G (Le (ArithmeticTreeCodes.numeral 2) (ArithmeticTreeCodes.numeral 16))).
   apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition common_rebudget G P l w s a e n k q b f
 (HC:derives G (common P l w s a e n k)) (HQ:derives G (Le q s))
 (AB:derives G (Le a b)) (EF:derives G (Le e f))
 (CR:derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) b (bound l w q) (count_log P)))
 (ER:derives G (ArithmeticReadbackRawReserve.reserve (rate P) (Succ f) (bound l w q) (code_log P))) :
 derives G (common P l w q b f n k).
Proof.
 pose proof (ArithmeticJointReadbackAtomic.common_smaller G P l w s a e n k w q HC (reflexive G w) HQ) as CH.
 unfold common;apply and_intro;[exact (common_log_floor G P l w q a e n k CH)|].
 apply and_intro;[exact (common_mass_ceiling G P l w q a e n k CH)|].
 apply and_intro;[exact (common_mass_resource_bound G P l w q a e n k CH)|].
 apply and_intro;[eapply transitive;[exact (common_count_floor G P l w q a e n k CH)|exact AB]|].
 apply and_intro;[eapply transitive;[exact (common_source_count G P l w q a e n k CH)|apply ArithmeticExponentLaws.monotone;exact AB]|].
 apply and_intro;[eapply transitive;[exact (common_source_envelope G P l w q a e n k CH)|exact EF]|].
 apply and_intro;[exact CR|apply and_intro;[exact ER|]].
 apply and_intro;[exact (common_target_context G P l w q a e n k CH)|].
 apply and_intro;[exact (common_input_context G P l w q a e n k CH)|apply eq_reflexivity].
Defined.
Definition weak_transport G P n k E t d u x y p
 (HM:derives G (conditions P)) (HE:derives G (scoped P n k E))
 (HW:derives G (read P ArithmeticNormalizedProgram.WeakTarget k t d u p))
 (RX:derives G (raw P n E t x)) (RY:derives G (raw P n E u y))
 (BN:derives G (Le n (endpoint P))) (BX:derives G (Le x (endpoint P)))
 (BY:derives G (Le y (endpoint P))) (BP:derives G (Le p (mass_limit (mass_resource P)))) :
 derives G (read P ArithmeticNormalizedProgram.WeakTarget n x d y p).
Proof.
 apply and_intro;[exact (and_left _ _ _ HW)|].
 pose (f:=fun i=>match i with
 |0=>syntax_bound P|1=>syntax_table P|2=>normal_bound P|3=>normal_table P
 |4=>map_bound P|5=>map_table P|6=>map_bound P|7=>raw_table P
 |8=>syntax_bound P|9=>syntax_table P|10=>normal_bound P|11=>normal_table P
 |12=>endpoint P|13=>code_limit (mass_resource P)|14=>n|15=>k|16=>E|17=>t|18=>d|19=>u|20=>x|_=>y end).
 change (derives G (ArithmeticUniformRawWeakSyntax.output f)).
 apply ArithmeticUniformRawWeak.transport.
 unfold ArithmeticUniformRawWeakSyntax.inputs,f;cbn [ArithmeticCountedModelSyntax.conjunction].
 apply and_intro;[exact (original_model G P HM)|].
 apply and_intro;[exact (normal_model G P HM)|].
 apply and_intro;[exact (environment_model G P HM)|].
 apply and_intro;[exact (raw_model G P HM)|].
 apply and_intro;[exact (original_model G P HM)|].
 apply and_intro;[exact (normal_model G P HM)|].
 apply and_intro;[exact (weak_original_capacity G P HM)|].
 apply and_intro;[exact (weak_normal_capacity G P HM)|].
 apply and_intro;[exact HE|].
 apply and_intro;[exact (and_right _ _ _ HW)|].
 apply and_intro;[exact RX|].
 apply and_intro;[exact RY|].
 apply and_intro;[exact BN|].
 apply and_intro;[exact BX|].
 apply and_intro;[exact (fact_code G (mass_resource P) (mass_table P) d p (mass_model G P HM) (and_left _ _ _ HW) BP)|].
 apply and_intro;[exact BY|apply eq_reflexivity].
Defined.
Definition expand_values G P l w s a e n k x d y v z p q c o
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n k))
 (HZ:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P) (atom CConversion) z))
 (HW:derives G (read P ArithmeticNormalizedProgram.WeakTarget n x d y p))
 (HP:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p q) s))
 (HO:derives G (Le o (bound l w q)))
 (HR:derives G (read P ArithmeticNormalizedProgram.ReadN n y c v o))
 (BN:derives G (Le n (endpoint P))) (BX:derives G (Le x (endpoint P)))
 (BV:derives G (Le v (endpoint P))) : derives G (result P n x v (bound l w s)).
Proof.
 assert (HB:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p o) (bound l w s))).
 { eapply transitive;[apply ArithmeticReadbackMassConstructors.binary_budget;[apply input_bound|exact HO]|].
   apply bound_monotone;[apply reflexive|apply reflexive|exact HP]. }
 eapply result_from_read;[exact HM|exact HC|exact HB|].
 eapply ArithmeticReadbackSupportAssembly.expand;
 [exact (mass_model G P HM)|exact (normal_model G P HM)|exact (assembly_capacity G P HM)|exact HZ|exact HW|exact HR| |exact BN|exact BX|exact BV].
 eapply transitive;[exact HB|exact (output_mass G P l w s a e n k HC)].
Defined.
Definition expand_result G P l w s a e n k x d y v z p q
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n k))
 (HZ:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P) (atom CConversion) z))
 (HW:derives G (read P ArithmeticNormalizedProgram.WeakTarget n x d y p))
 (HP:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass z p q) s))
 (HR:derives G (result P n y v (bound l w q)))
 (BN:derives G (Le n (endpoint P))) (BX:derives G (Le x (endpoint P)))
 (BV:derives G (Le v (endpoint P))) : derives G (result P n x v (bound l w s)).
Proof.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HC) as PHC;unfold ArithmeticQuantifierBlocks.raise in PHC;rewrite common_rename in PHC.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HZ) as PHZ;unfold ArithmeticQuantifierBlocks.raise in PHZ;rewrite ArithmeticCertificateMassProgram.fact_rename,carrier_rename in PHZ.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HW) as PHW;unfold ArithmeticQuantifierBlocks.raise in PHW;rewrite read_rename in PHW.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HP) as PHP;unfold ArithmeticQuantifierBlocks.raise in PHP;cbn [rename_formula] in PHP.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BN) as PBN;unfold ArithmeticQuantifierBlocks.raise in PBN;cbn [rename_formula] in PBN.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BX) as PBX;unfold ArithmeticQuantifierBlocks.raise in PBX;cbn [rename_formula] in PBX.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BV) as PBV;unfold ArithmeticQuantifierBlocks.raise in PBV;cbn [rename_formula] in PBV.

 unfold result,ArithmeticReadbackSupportSyntax.certificate in HR;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 eapply expand_values;
 [relax PHM|relax PHC|relax PHZ|relax PHW|relax PHP|eapply and_left;apply here|eapply and_right;apply here|relax PBN|relax PBX|relax PBV].
Defined.

Definition expansion_value P n t d c v u:=And
 (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])
 (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;u;c;v]).
Definition expansion_view P n t d c v:=BEx (normal_bound P)
 (expansion_value (rename_parameters Datatypes.S P) (shift_term n) (shift_term t) (shift_term d)
 (shift_term c) (shift_term v) (Var 0)).
Lemma expansion_value_rename P n t d c v u rho : rename_formula rho (expansion_value P n t d c v u)=expansion_value
 (rename_parameters rho P) (rename_term rho n) (rename_term rho t) (rename_term rho d) (rename_term rho c) (rename_term rho v) (rename_term rho u).
Proof. unfold expansion_value;cbn [rename_formula];rewrite !ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma expansion_value_subst P n t d c v u rho : subst_formula rho (expansion_value P n t d c v u)=expansion_value
 (subst_parameters rho P) (subst_term rho n) (subst_term rho t) (subst_term rho d) (subst_term rho c) (subst_term rho v) (subst_term rho u).
Proof. unfold expansion_value,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma expansion_view_rename P n t d c v rho : rename_formula rho (expansion_view P n t d c v)=expansion_view
 (rename_parameters rho P) (rename_term rho n) (rename_term rho t) (rename_term rho d) (rename_term rho c) (rename_term rho v).
Proof. unfold expansion_view,BEx;cbn [rename_formula rename_term];rewrite expansion_value_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Definition expansion_introduce G P n t d c v u
 (HW:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u]))
 (HR:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;u;c;v])) :
 derives G (expansion_view P n t d c v).
Proof.
 apply (ex_intro _ _ u);cbn [inst subst_formula subst_term replace_zero].
 rewrite expansion_value_subst,parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;d;u] 3 HW)|apply and_intro;assumption].
Defined.
Definition expand_readback G P n t d c v (HM:derives G (conditions P))
 (HF:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;t;binary CConversion d c;v])) :
 derives G (expansion_view P n t d c v).
Proof.
 pose proof (ArithmeticNormalizedInversion.selected_view G ArithmeticNormalizedProgram.ReadN 2 CConversion _
 (ArithmeticNormalizedInversion.normal_script_plan CConversion) _ _ _ _ _ [n;t;binary CConversion d c;v]
 (ArithmeticTreeCodes.pair_term d c) eq_refl (normal_model G P HM) HF) as HV.
 eapply ArithmeticRelativeHornCases.run;[|exact HV];split;[|exact tt].
 unfold branch,ArithmeticQuantifierBlocks.raise;rewrite expansion_view_rename.
 match goal with |-derives ?K _=>
 pose proof (argument K ArithmeticNormalizedProgram.read_expand (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;binary CConversion d c;v] 0 eq_refl (here _ _)) as EN;
 pose proof (argument K ArithmeticNormalizedProgram.read_expand (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;binary CConversion d c;v] 1 eq_refl (here _ _)) as ET;
 pose proof (argument K ArithmeticNormalizedProgram.read_expand (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;binary CConversion d c;v] 2 eq_refl (here _ _)) as EC;
 pose proof (argument K ArithmeticNormalizedProgram.read_expand (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [n;t;binary CConversion d c;v] 3 eq_refl (here _ _)) as EV;
 pose proof (recursive_premise K ArithmeticNormalizedProgram.read_expand (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [n;t;binary CConversion d c;v]) 0
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;Var 1;Var 2;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HW;
 pose proof (recursive_premise K ArithmeticNormalizedProgram.read_expand (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [n;t;binary CConversion d c;v]) 1
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [Var 0;Var 5;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HR end.
 cbn [nth] in EC;unfold up in EC;rewrite binary_rename in EC.
 eapply expansion_introduce.
 - eapply ArithmeticFactTransport.transport;[|exact HW].
   split;[exact EN|split;[exact ET|split;[eapply binary_first;exact EC|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact HR].
   split;[exact EN|split;[apply eq_reflexivity|split;[eapply binary_second;exact EC|split;[exact EV|exact tt]]]].
Defined.
End ArithmeticJointReadbackExpansion.
Print Assumptions ArithmeticJointReadbackExpansion.weak_transport.
Print Assumptions ArithmeticJointReadbackExpansion.expand_result.
Print Assumptions ArithmeticJointReadbackExpansion.expand_readback.
