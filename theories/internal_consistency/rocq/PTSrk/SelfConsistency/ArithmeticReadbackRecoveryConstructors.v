(** Structural readback recovery. Leaves recover original scope, atomic
    wrappers preserve all raw data, and annotated nodes pass actual count and
    scope witnesses to both children under the fixed reserves. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHornProofs ArithmeticClauseAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShapeModelRecovery ArithmeticSubstitutionModelRecovery
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetCodeSetup ArithmeticWeakTargetNodesSyntax
 ArithmeticTermNodesProgram ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticReadbackStepReserve
 ArithmeticRecoveredReadbackStep ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackFunctionSyntax ArithmeticTermNodesRecovery ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import ArithmeticWeakTargetModelRecovery ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySetup ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticTermNodesBounds ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoverySyntax ArithmeticRawExponentBudget
 ArithmeticAdditionOrder ArithmeticReadbackCountReserve ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackRecoveryResources ArithmeticReadbackConstructors
 ArithmeticReadbackNodeCases ArithmeticScopeViews ArithmeticTermNodesViews ArithmeticWeakTargetNodeValues.
Module ArithmeticReadbackRecoveryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction ArithmeticReadbackShapeSyntax.ArithmeticReadbackShapeSyntax.

Import ArithmeticStrongInduction.ArithmeticStrongInduction.
Import ArithmeticReadbackRecoverySetup.ArithmeticReadbackRecoverySetup
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticReadbackRecoverySyntax.ArithmeticReadbackRecoverySyntax.
Import ArithmeticReadbackRecoveryResources.ArithmeticReadbackRecoveryResources
 ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition leaf G variable P n a s ell e (HM:derives G (conditions P))
 (HI:derives G (data P false (atom (ArithmeticReadbackConstructors.leaf_tag variable)) n
 (unary (ArithmeticReadbackConstructors.leaf_tag variable) a) (unary (ArithmeticReadbackConstructors.leaf_tag variable) a) s ell e)) :
 derives G (result P false n (unary (ArithmeticReadbackConstructors.leaf_tag variable) a)
 (atom (ArithmeticReadbackConstructors.leaf_tag variable)) (unary (ArithmeticReadbackConstructors.leaf_tag variable) a)).
Proof.
 eapply ArithmeticReadbackConstructors.leaf;[exact (target_normal_model G P HM)| |].
 - eapply ArithmeticWeakTargetModelRecovery.scoped;[exact (weak_models G P HM)|exact (data_scope G P false _ n _ _ s ell e HI)| |].
   + apply successor_right;eapply transitive;[exact (context_bound G P false _ n _ _ s ell e HI)|apply ArithmeticAdditionCancellation.extend_right].
   + eapply transitive;[exact (input_bound G P false _ n _ _ s ell e HI)|apply ArithmeticDigitBounds.extend_left].
 - eapply (target_head G false P);[exact HM|exact (context_bound G P false _ n _ _ s ell e HI)|exact (input_bound G P false _ n _ _ s ell e HI)|exact (data_certificate G P false _ n _ _ s ell e HI)|exact (data_output G P false _ n _ _ s ell e HI)].
Defined.
Definition atomic G P b n t v s ell e d
 (HM:derives G (conditions P)) (HP:derives G (before (property P) b))
 (EC:derives G (Eq (unary CVar d) b))
 (HI:derives G (data P true (unary CVar d) n t v s ell e))
 (HF:derives G (read P false n t d v)) : derives G (result P true n t (unary CVar d) v).
Proof.
 assert (DC:derives G (Le (Succ d) (unary CVar d))) by apply ArithmeticPairDeductions.right_bound.
 assert (RT:derives G (result P false n t d v)).
 { eapply prior;[exact HP|eapply right_equality;[exact EC|exact DC]|].
   eapply child_data;[exact HI|exact DC|apply context_child;exact DC|apply reflexive|apply reflexive|apply reflexive|exact HF|exact (data_scope G P true _ n t v s ell e HI)|exact (data_count G P true _ n t v s ell e HI)]. }
 eapply ArithmeticReadbackConstructors.atomic;[exact (target_normal_model G P HM)|exact RT|].
 eapply (target_head G true P);[exact HM|exact (context_bound G P true _ n t v s ell e HI)|exact (input_bound G P true _ n t v s ell e HI)|exact (data_certificate G P true _ n t v s ell e HI)|exact (data_output G P true _ n t v s ell e HI)].
Defined.
Definition node_values G q P c n a b da db x y s ell e i j
 (HM:derives G (conditions P)) (HP:derives G (before (property P) c))
 (EC:derives G (Eq (binary (certificate_tag q) da db) c))
 (HI:derives G (data P (normal q) (binary (certificate_tag q) da db) n (binary (tag q) a b) (binary (tag q) x y) s ell e))
 (FA:derives G (read P (first_normal q) n a da x))
 (FB:derives G (read P true (next q n) b db y))
 (CP:derives G (ArithmeticTermNodesViews.point (count_bound P) (count_table P) s a b i j)) :
 derives G (result P (normal q) n (binary (tag q) a b) (binary (certificate_tag q) da db) (binary (tag q) x y)).
Proof.
 pose proof (ArithmeticBinaryConstructors.first_bound G (certificate_tag q) da db) as DA.
 pose proof (ArithmeticBinaryConstructors.second_bound G (certificate_tag q) da db) as DB.
 pose proof (ArithmeticScopeViews.node_children G q (source_bound P) (source_table P) n a b
 (source_model G P HM) (data_scope G P (normal q) _ n _ _ s ell e HI)) as SC.
 assert (RA:derives G (result P (first_normal q) n a da x)).
 { eapply prior;[exact HP|eapply right_equality;[exact EC|exact DA]|].
   eapply child_data;[exact HI|exact DA|apply context_child;exact DA|apply forget_successor,first_bound|apply forget_successor,first_bound| |exact FA|exact (and_left _ _ _ SC)|eapply and_left;eapply and_right;exact CP].
   exact (ArithmeticWeakTargetNodeValues.left_count G (count_bound P) (count_table P) s a b i j CP). }
 assert (RB:derives G (result P true (next q n) b db y)).
 { eapply prior;[exact HP|eapply right_equality;[exact EC|exact DB]|].
   eapply child_data;[exact HI|exact DB|apply context_node;exact DB|apply forget_successor,second_bound|apply forget_successor,second_bound| |exact FB|exact (and_right _ _ _ SC)|eapply and_right;eapply and_right;exact CP].
   exact (ArithmeticWeakTargetNodeValues.right_count G (count_bound P) (count_table P) s a b i j CP). }
 eapply ArithmeticReadbackConstructors.node;[exact (target_normal_model G P HM)|exact RA|exact RB|].
 eapply (target_head G (normal q) P);[exact HM|exact (context_bound G P (normal q) _ n _ _ s ell e HI)|exact (input_bound G P (normal q) _ n _ _ s ell e HI)|exact (data_certificate G P (normal q) _ n _ _ s ell e HI)|exact (data_output G P (normal q) _ n _ _ s ell e HI)].
Defined.
Definition node G q P c n a b da db x y s ell e
 (HM:derives G (conditions P)) (HP:derives G (before (property P) c))
 (EC:derives G (Eq (binary (certificate_tag q) da db) c))
 (HI:derives G (data P (normal q) (binary (certificate_tag q) da db) n (binary (tag q) a b) (binary (tag q) x y) s ell e))
 (FA:derives G (read P (first_normal q) n a da x))
 (FB:derives G (read P true (next q n) b db y)) :
 derives G (result P (normal q) n (binary (tag q) a b) (binary (certificate_tag q) da db) (binary (tag q) x y)).
Proof.
 pose proof (ArithmeticTermNodesViews.node_view G q (count_bound P) (count_table P) a b s
 (count_model G P HM) (data_count G P (normal q) _ n _ _ s ell e HI)) as CV.
 pose proof (push 2 (count_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (count_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 2 (count_bound P) G _ EC) as PE;unfold raise in PE;cbn [rename_formula] in PE;rewrite binary_rename in PE.
 pose proof (push 2 (count_bound P) G _ HI) as PI;unfold raise in PI;rewrite data_rename,!binary_rename in PI.
 pose proof (push 2 (count_bound P) G _ FA) as PA;unfold raise in PA;rewrite read_rename in PA.
 pose proof (push 2 (count_bound P) G _ FB) as PB;unfold raise in PB;rewrite read_rename,next_rename in PB.
 unfold ArithmeticTermNodesViews.view in CV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact CV].
 unfold raise;rewrite result_rename,!binary_rename.
 eapply node_values;[relax PM|relax PP|relax PE|relax PI|relax PA|relax PB|apply here].
Defined.
End ArithmeticReadbackRecoveryConstructors.
Print Assumptions ArithmeticReadbackRecoveryConstructors.atomic.
Print Assumptions ArithmeticReadbackRecoveryConstructors.node.
