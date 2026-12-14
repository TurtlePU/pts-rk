(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNumeralDeductions.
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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackAtomic ArithmeticJointReadbackLeaves ArithmeticWorkerWorkPositive ArithmeticReadbackNodeCases ArithmeticHereditaryFunctionLeaves.
Module ArithmeticJointReadbackNeutral.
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
Import ArithmeticJointReadbackLeaves.ArithmeticJointReadbackLeaves.
Definition neutral_branch G P rule tag y args n f d F r u v
 (EH:ArithmeticHornProofs.head (body rule)=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA args)
 (EO:nth 3 args Zero=unary tag y) (HD:tag<>TLam)
 (HM:derives G (conditions P))
 (HA:derives G (source P ArithmeticWorkerWorkProgram.Apply [r;n;F;u;v])) :
 branch rule G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [n;f;d;F]) (Eq (binary TApp F u) v).
Proof.
 pose proof (push (local_count (body rule)) (normal_bound P) G _ HM) as PM;unfold ArithmeticQuantifierBlocks.raise in PM;rewrite conditions_rename in PM.
 pose proof (push (local_count (body rule)) (normal_bound P) G _ HA) as PA;unfold ArithmeticQuantifierBlocks.raise in PA;rewrite source_rename in PA;cbn [map rename_term] in PA.
 unfold branch,ArithmeticQuantifierBlocks.raise;cbn [rename_formula];rewrite binary_rename.
 match goal with |-derives ?D _=>
 pose proof (argument D rule (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA) args [n;f;d;F] 3 EH (here _ _)) as ET;
 rewrite EO in ET;cbn [nth] in ET;
 assert (HP:derives D (source (up_parameters (local_count (body rule)) P) ArithmeticWorkerWorkProgram.Apply
 [up (local_count (body rule)) r;up (local_count (body rule)) n;unary tag y;up (local_count (body rule)) u;up (local_count (body rule)) v])) by
 (eapply ArithmeticFactTransport.transport;[|relax PA];repeat split;try apply eq_reflexivity;apply symmetry;exact ET) end.
 eapply ArithmeticEquality.transitivity.
 - apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact ET|apply eq_reflexivity].
 - eapply (ArithmeticHereditaryFunctionLeaves.neutral_value _ (source_function_frame (up_parameters (local_count (body rule)) P)) tag (up (local_count (body rule)) r) (up (local_count (body rule)) n) y (up (local_count (body rule)) u) (up (local_count (body rule)) v));[exact HD| |exact HP].
   eapply source_function_models;relax PM.
Defined.
Definition atomic_neutral G P n f d F r u v
 (HM:derives G (conditions P))
 (HR:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadA [n;f;d;F]))
 (HA:derives G (source P ArithmeticWorkerWorkProgram.Apply [r;n;F;u;v])) :
 derives G (Eq (binary TApp F u) v).
Proof.
 eapply ArithmeticNormalizedFacts.cases;[|exact (normal_model G P HM)|exact HR].
 split;[eapply (neutral_branch G P ArithmeticNormalizedProgram.read_sort TSort (Var 1) [Var 0;unary TSort (Var 1);atom TSort;unary TSort (Var 1)] n f d F r u v);[reflexivity|reflexivity|discriminate|exact HM|exact HA]|].
 split;[eapply (neutral_branch G P ArithmeticNormalizedProgram.read_variable TVar (Var 1) [Var 0;unary TVar (Var 1);atom TVar;unary TVar (Var 1)] n f d F r u v);[reflexivity|reflexivity|discriminate|exact HM|exact HA]|].
 split;[eapply (neutral_branch G P ArithmeticNormalizedProgram.read_product TPi (ArithmeticTreeCodes.pair_term (Var 5) (Var 6)) [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] n f d F r u v);[reflexivity|reflexivity|discriminate|exact HM|exact HA]|].
 split;[eapply (neutral_branch G P ArithmeticNormalizedProgram.read_application TApp (ArithmeticTreeCodes.pair_term (Var 5) (Var 6)) [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)] n f d F r u v);[reflexivity|reflexivity|discriminate|exact HM|exact HA]|].
 exact tt.
Defined.
Definition neutral_mass p q:=ArithmeticReadbackMassConstructors.unary_mass (Succ (atom CVar))
 (ArithmeticReadbackMassConstructors.binary_mass (Succ (atom TApp)) p q).
Definition neutral_below_beta G p q : derives G (Le (neutral_mass p q) (ArithmeticReadbackMassLinear.beta_mass p q Zero)).
Proof.
 apply successor_monotone,ArithmeticAdditionOrder.monotone.
 - change (derives G (Le (ArithmeticTreeCodes.numeral 22) (ArithmeticTreeCodes.numeral 26))).
   apply ArithmeticNumeralDeductions.order;lia.
 - eapply transitive;[|apply ArithmeticReadbackMassConstructors.join_left].
   apply successor_monotone,ArithmeticAdditionOrder.left_monotone.
   change (derives G (Le (ArithmeticTreeCodes.numeral 9) (ArithmeticTreeCodes.numeral 10))).
   apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition neutral_budget G l w s p q
 (HL:derives G (Le (ArithmeticTreeCodes.numeral 8) l))
 (HW:derives G (Le (Succ Zero) w)) (HS:derives G (Le (Succ Zero) s))
 (HP:derives G (Le p s)) (HQ:derives G (Le q (Exp l))) :
 derives G (Le (neutral_mass p q) (bound l w s)).
Proof.
 eapply transitive;[apply neutral_below_beta|].
 eapply transitive;[exact (ArithmeticReadbackMassLinear.beta_bound G l Zero s p q Zero HL HS HP HQ (zero G _))|].
 apply bound_monotone;[apply reflexive|exact HW|apply reflexive].
Defined.
Definition neutral_read G P n f d F u e U p q
 (HM:derives G (conditions P))
 (HF:derives G (read P ArithmeticNormalizedProgram.ReadA n f d F p))
 (HU:derives G (read P ArithmeticNormalizedProgram.ReadN n u e U q))
 (HB:derives G (Le (neutral_mass p q) (mass_limit (mass_resource P))))
 (BN:derives G (Le n (endpoint P)))
 (BT:derives G (Le (binary TApp f u) (endpoint P)))
 (BV:derives G (Le (binary TApp F U) (endpoint P))) :
 derives G (read P ArithmeticNormalizedProgram.ReadN n (binary TApp f u)
 (unary CVar (binary TApp d e)) (binary TApp F U) (neutral_mass p q)).
Proof.
 assert (HI:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass (Succ (atom TApp)) p q) (mass_limit (mass_resource P)))).
 { eapply transitive;[apply ArithmeticReadbackMassConstructors.join_right|exact HB]. }
 assert (MT:derives G (ArithmeticCertificateMassProgram.fact (carrier (mass_resource P)) (mass_table P) (atom TApp) (Succ (atom TApp)))).
 { apply ArithmeticReadbackMassConstructors.tag_fact;[exact (mass_model G P HM)|].
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|exact HI]. }
 pose proof (ArithmeticReadbackSupportAssembly.node G AppNode (mass_resource P) (endpoint P) (mass_table P)
 (syntax_table P) (Succ (syntax_bound P)) (normal_bound P) (normal_table P) n f u d e F U
 (Succ (atom TApp)) p q (mass_model G P HM) (normal_model G P HM) (assembly_capacity G P HM) MT HF HU HI BN BT BV) as HA.
 eapply ArithmeticReadbackSupportAssembly.atomic;
 [exact (mass_model G P HM)|exact (normal_model G P HM)|exact (assembly_capacity G P HM)| |exact HA|exact HB|exact BN|exact BT|exact BV].
 apply ArithmeticReadbackMassConstructors.tag_fact;[exact (mass_model G P HM)|].
 eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|exact HB].
Defined.
Definition application_atomic_values G P r n f c F u d U v w l s q a e p
 (HM:derives G (conditions P))
 (HI:derives G (application P r n f (unary CVar c) F u d U v w l s q a e))
 (HP:derives G (Le p s))
 (HF:derives G (read P ArithmeticNormalizedProgram.ReadA n f c F p)) :
 derives G (result P n (binary TApp f u) v (bound l w s)).
Proof.
 pose proof (application_resources G P r n f _ F u d U v w l s q a e HI) as HC.
 pose proof (application_source G P r n f _ F u d U v w l s q a e HI) as HA.
 pose proof (atomic_neutral G P n f c F r U v HM (and_right _ _ _ HF) HA) as EV.
 assert (HB:derives G (Le (neutral_mass p q) (bound l w s))).
 { apply neutral_budget;[exact (common_log_floor G P l w s a e n n HC)| | |exact HP|exact (application_argument_mass G P r n f _ F u d U v w l s q a e HI)].
   - exact (ArithmeticWorkerWorkPositive.positive G _ _ _ _ ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v] w eq_refl (work_model G P HM) (application_work G P r n f _ F u d U v w l s q a e HI)).
   - exact (read_positive G P ArithmeticNormalizedProgram.ReadN n f (unary CVar c) F s HM (application_function G P r n f _ F u d U v w l s q a e HI)). }
 eapply ArithmeticReadbackSupportSyntax.certificate_v_equal;[exact EV|].
 eapply result_from_read;[exact HM|exact HC|exact HB|].
 eapply neutral_read;[exact HM|exact HF|exact (application_argument G P r n f _ F u d U v w l s q a e HI)| | | |].
 - eapply transitive;[exact HB|exact (output_mass G P l w s a e n n HC)].
 - eapply transitive;[exact (target_context_bound G P l w s a e n n HC)|apply ArithmeticAdditionCancellation.extend_right].
 - exact (raw_bound G P l w s a e n n _ HC (application_code G P r n f _ F u d U v w l s q a e HI)).
 - eapply left_equality;[apply symmetry;exact EV|].
   eapply source_endpoint_bound;[exact HC|].
   apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Apply) [r;n;F;U;v] 4 HA).
Defined.
Definition application_atomic G P r n f c F u d U v w l s q a e
 (HM:derives G (conditions P))
 (HI:derives G (application P r n f (unary CVar c) F u d U v w l s q a e)) :
 derives G (result P n (binary TApp f u) v (bound l w s)).
Proof.
 pose proof (application_function G P r n f _ F u d U v w l s q a e HI) as HF.
 pose proof (ArithmeticJointReadbackAtomic.atomic_readback G P n f c F HM (and_right _ _ _ HF)) as RA.
 pose proof (ArithmeticCertificateMassViews.pair_view G (carrier (mass_resource P)) (mass_table P) (atom CVar) c s
 (mass_model G P HM) (and_left _ _ _ HF)) as HMASSVIEW.
 pose proof (push 2 (carrier (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;try rewrite unary_rename in PHM.
 pose proof (push 2 (carrier (mass_resource P)) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite application_rename in PHI;cbn [map rename_term] in PHI;try rewrite unary_rename in PHI.
 pose proof (push 2 (carrier (mass_resource P)) G _ RA) as PRA;unfold ArithmeticQuantifierBlocks.raise in PRA;rewrite ArithmeticNormalizedFacts.fact_rename in PRA;cbn [map rename_term] in PRA;try rewrite unary_rename in PRA.
 unfold ArithmeticCertificateMassViews.view in HMASSVIEW;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HMASSVIEW].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename,binary_rename.
 eapply application_atomic_values;[relax PHM|relax PHI| |].
 - eapply transitive;[apply successor_right,ArithmeticDigitBounds.extend_left|eapply and_left;apply here].
 - apply and_intro;[eapply and_right;eapply and_right;apply here|relax PRA].
Defined.
End ArithmeticJointReadbackNeutral.
Print Assumptions ArithmeticJointReadbackNeutral.application_atomic.
