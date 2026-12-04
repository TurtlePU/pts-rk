(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackResources ArithmeticReadbackConstructors ArithmeticNumeralDeductions ArithmeticReadbackMassConstructors ArithmeticRawReplacementFunctionLeaves ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionLeaves ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryInversion ArithmeticNaturalFunctionality ArithmeticTreeDeductions ArithmeticHereditaryCarrier ArithmeticScopeViews ArithmeticRawReplacementInversion ArithmeticSharedEnvironmentAgreement.
Module ArithmeticJointReadbackVariables.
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

Import ArithmeticJointReadbackResources.ArithmeticJointReadbackResources.
Definition source_variable_lookup G P r n E a i v
 (HM:derives G (conditions P))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HF:derives G (source P ArithmeticWorkerWorkProgram.Replace [r;n;E;unary TVar a;v])) :
 derives G (ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) ArithmeticHereditaryProgram.EnvGet [E;i;v]).
Proof.
 pose proof (push 6 (source_bound P) G _ HM) as PM;unfold ArithmeticQuantifierBlocks.raise in PM;rewrite conditions_rename in PM.
 pose proof (push 6 (source_bound P) G _ HN) as PN;unfold ArithmeticQuantifierBlocks.raise in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticHereditaryInversion.replace_invert G TVar _ _ _ _ _ r n E a v (source_model G P HM) HF)].
 split;[|exact tt].
 unfold branch,ArithmeticQuantifierBlocks.raise;rewrite ArithmeticHereditaryFacts.fact_rename;cbn [map rename_term].
 match goal with |-derives ?D _=>
 pose proof (argument D ArithmeticHereditaryProgram.replace_variable (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace)
 [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;unary TVar a;v] 2 eq_refl (here _ _)) as EE;
 pose proof (argument D ArithmeticHereditaryProgram.replace_variable (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace)
 [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;unary TVar a;v] 3 eq_refl (here _ _)) as EA;
 pose proof (argument D ArithmeticHereditaryProgram.replace_variable (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace)
 [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;unary TVar a;v] 4 eq_refl (here _ _)) as EV;
 pose proof (recursive_premise D ArithmeticHereditaryProgram.replace_variable (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;unary TVar a;v]) 0 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet) [Var 2;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HG;
 pose proof (external_premise D ArithmeticHereditaryProgram.replace_variable (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;unary TVar a;v]) 0 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HL end.
 cbn [nth] in EA;unfold up in EA;rewrite unary_rename in EA.
 match goal with |-derives ?D _=>
 assert (NI:derives D (fact (up 6 (syntax_table P)) (Succ (up 6 (syntax_bound P))) Natural [up 6 a;Var 4])) by
 (eapply ArithmeticFactTransport.transport;[|exact HL];split;[eapply ArithmeticTreeDeductions.unary_injective;exact EA|split;[apply eq_reflexivity|exact tt]]);
 assert (EI:derives D (Eq (up 6 i) (Var 4))) by
 (eapply ArithmeticNaturalFunctionality.natural_unique;
  [eapply original_model;relax PM|relax PN|exact NI]) end.
 eapply ArithmeticFactTransport.transport;[|exact HG].
 split;[exact EE|split;[apply symmetry;exact EI|split;[exact EV|exact tt]]].
Defined.
Definition mapped_source_lookup G P r n E a i v
 (HM:derives G (conditions P))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HF:derives G (source P ArithmeticWorkerWorkProgram.Replace [r;n;E;unary TVar a;v])) :
 derives G (ArithmeticReadbackSupportSyntax.lookup (map_bound P) (map_table P) E i v).
Proof.
 eapply ArithmeticHereditaryCarrier.two_model_fact;
 [exact (source_capacity G P HM)|apply reflexive|exact (original_model G P HM)|exact (original_model G P HM)|
  exact (source_model G P HM)|exact (environment_model G P HM)|].
 exact (source_variable_lookup G P r n E a i v HM HN HF).
Defined.
Definition variable_from_lookup G P r n k E F j x v w l s a e i
 (HM:derives G (conditions P))
 (HI:derives G (replacement P false r n k E F (unary TVar j) (atom TVar) (unary TVar j) x v w l s a e))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [j;i]))
 (HG:derives G (ArithmeticReadbackSupportSyntax.lookup (map_bound P) (map_table P) E i x)) :
 derives G (result P n x v (bound l w s)).
Proof.
 pose proof (replacement_resources G P false r n k E F _ _ _ x v w l s a e HI) as HC.
 eapply result_enlarge;[exact HM|exact (output_mass G P l w s a e n k HC)| |].
 - apply environment_bound;[|apply reflexive].
   exact (read_positive G P ArithmeticNormalizedProgram.ReadA k (unary TVar j) (atom TVar) (unary TVar j) s HM
   (replacement_read G P false r n k E F _ _ _ x v w l s a e HI)).
 - eapply ArithmeticReadbackSupportSyntax.use_environment;
   [exact (replacement_environment G P false r n k E F _ _ _ x v w l s a e HI)| |exact HG|].
   + eapply ArithmeticScopeViews.variable_bound;[exact (original_model G P HM)|exact (replacement_input_scope G P false r n k E F _ _ _ x v w l s a e HI)|exact HN].
   + exact (mapped_source_lookup G P r n F j i v HM HN (replacement_source G P false r n k E F _ _ _ x v w l s a e HI)).
Defined.
Definition replacement_variable G P r n k E F j x v w l s a e
 (HM:derives G (conditions P))
 (HI:derives G (replacement P false r n k E F (unary TVar j) (atom TVar) (unary TVar j) x v w l s a e)) :
 derives G (result P n x v (bound l w s)).
Proof.
 pose proof (push 5 (map_bound P) G _ HM) as PM;unfold ArithmeticQuantifierBlocks.raise in PM;rewrite conditions_rename in PM.
 pose proof (push 5 (map_bound P) G _ HI) as PI;unfold ArithmeticQuantifierBlocks.raise in PI;rewrite replacement_rename in PI;rewrite !unary_rename in PI.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticRawReplacementInversion.replace_invert G TVar _ _ _ _ _ n E j x (raw_model G P HM) (replacement_raw G P false r n k E F _ _ _ x v w l s a e HI))].
 split;[|exact tt].
 unfold branch,ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 match goal with |-derives ?D _=>
 pose proof (argument D ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (map_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;unary TVar j;x] 1 eq_refl (here _ _)) as EE;
 pose proof (argument D ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (map_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;unary TVar j;x] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument D ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (map_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Replace)
 [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;unary TVar j;x] 3 eq_refl (here _ _)) as EX;
 pose proof (recursive_premise D ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (map_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;unary TVar j;x]) 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get) [Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HG;
 pose proof (external_premise D ArithmeticRawReplacementProgram.variable_rule (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (map_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;E;unary TVar j;x]) 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HN end.
 cbn [nth] in EJ;unfold up in EJ;rewrite unary_rename in EJ.
 eapply variable_from_lookup;[relax PM|relax PI| |].
 - eapply ArithmeticFactTransport.transport;[|exact HN].
   split;[eapply ArithmeticTreeDeductions.unary_injective;exact EJ|split;[apply eq_reflexivity|exact tt]].
 - eapply ArithmeticSharedEnvironmentAgreement.get_preserved with (src:=false) (dst:=true);
   [eapply raw_model;relax PM|eapply environment_model;relax PM|].
   eapply ArithmeticFactTransport.transport;[|exact HG].
   split;[exact EE|split;[apply eq_reflexivity|split;[exact EX|exact tt]]].
Defined.
End ArithmeticJointReadbackVariables.
Print Assumptions ArithmeticJointReadbackVariables.replacement_variable.
