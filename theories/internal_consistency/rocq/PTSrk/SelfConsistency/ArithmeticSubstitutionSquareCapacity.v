(** Fixed elementary carrier for the constructed substitution square.
    Every capacity is an arithmetic conclusion, independent of helper tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticNormalCarrier ArithmeticReadbackNormalTransport
 ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStandardChainSyntax ArithmeticStandardChainTransport
 ArithmeticReadbackStandardParameters ArithmeticReadbackStandardModelSyntax ArithmeticReadbackStandardModels
 ArithmeticReadbackStandardOutput ArithmeticReadbackStandardSyntax ArithmeticReadbackCostProgram.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackCommonChain
 ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticFixedTowerReserve
 ArithmeticForwardReservoir ArithmeticForwardTransitionBounds ArithmeticTowerSyntax ArithmeticTowerRowSyntax
 ArithmeticHistoryStandardBounds ArithmeticHistoryStandardStart ArithmeticForwardState ArithmeticForwardIterationSyntax
 ArithmeticConstructedForwardReadback ArithmeticConstructedStandardReadbackSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackForwardAdapter
 ArithmeticReadbackSubstitutionTransport ArithmeticConstructedSubstitutionSyntax
 ArithmeticCountedModelBounds ArithmeticModelTelescope ArithmeticModelCarrier ArithmeticStandardSubstitutionBudget
 ArithmeticSubstitutionFunctionality ArithmeticSubstitutionScope ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionReadbackSquare
 ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionModelSyntax ArithmeticCallEnvelope
 ArithmeticPairEnvelope ArithmeticExponentLaws.
Module ArithmeticSubstitutionSquareCapacity.


Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Definition source_cover G W : derives G (Le W (ArithmeticCountedModelBounds.sub W)).
Proof.
 eapply transitive;[apply ArithmeticCountedModelBounds.raw_source|].
 unfold ArithmeticCountedModelBounds.sub,ArithmeticRawSubstitutionModelSyntax.target.
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 unfold ArithmeticRawSubstitutionBounds.limit.
 eapply transitive;[|apply ArithmeticExponentLaws.monotone;apply ArithmeticCallEnvelope.level_increases].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 apply ArithmeticRawSubstitutionBounds.input_envelope.
Defined.
Definition limit W:=ArithmeticStandardChainSyntax.carrier
 (ArithmeticScopeCarrier.scope_limit (ArithmeticCountedModelBounds.sub W))
 (ArithmeticCountedModelBounds.common W) (ArithmeticCountedModelBounds.normal W)
 (ArithmeticCountedModelBounds.path W) (ArithmeticCountedModelBounds.standard W).
Lemma limit_rename W rho : rename_term rho (limit W)=limit (rename_term rho W).
Proof. unfold limit;rewrite ArithmeticStandardChainSyntax.carrier_rename,
 ArithmeticScopeCarrier.scope_limit_rename,ArithmeticCountedModelBounds.sub_rename,
 ArithmeticCountedModelBounds.common_rename,ArithmeticCountedModelBounds.normal_rename,
 ArithmeticCountedModelBounds.path_rename,ArithmeticCountedModelBounds.standard_rename;reflexivity. Qed.
Lemma limit_subst W rho : subst_term rho (limit W)=limit (subst_term rho W).
Proof. unfold limit;rewrite ArithmeticStandardChainSyntax.carrier_subst,
 ArithmeticScopeCarrier.scope_limit_subst,ArithmeticCountedModelBounds.sub_subst,
 ArithmeticCountedModelBounds.common_subst,ArithmeticCountedModelBounds.normal_subst,
 ArithmeticCountedModelBounds.path_subst,ArithmeticCountedModelBounds.standard_subst;reflexivity. Qed.
Definition capacity G W : derives G (ArithmeticSubstitutionReadbackSquare.capacities W (limit W)).
Proof. apply and_intro;[apply source_cover|apply and_intro;
 [apply ArithmeticStandardChainSyntax.extra|apply ArithmeticStandardChainSyntax.capacity]]. Defined.
Definition enlarge G W Z V (HC:derives G (ArithmeticSubstitutionReadbackSquare.capacities W Z))
 (HL:derives G (Le Z V)) : derives G (ArithmeticSubstitutionReadbackSquare.capacities W V).
Proof.
 apply and_intro;[eapply and_left;exact HC|].
 apply and_intro;[eapply transitive;[eapply and_left;eapply and_right;exact HC|exact HL]|].
 pose proof (and_right _ _ _ (and_right _ _ _ HC)) as HP.
 apply and_intro;[eapply transitive;[eapply and_left;exact HP|exact HL]|].
 apply and_intro;[eapply transitive;[eapply and_left;eapply and_right;exact HP|exact HL]|].
 apply and_intro;eapply transitive;[|exact HL| |exact HL].
 - eapply and_left;eapply and_right;eapply and_right;exact HP.
 - eapply and_right;eapply and_right;eapply and_right;exact HP.
Defined.
Definition from_bound G W Z (HL:derives G (Le (limit W) Z)) :
 derives G (ArithmeticSubstitutionReadbackSquare.capacities W Z).
Proof. exact (enlarge G W (limit W) Z (capacity G W) HL). Defined.
End ArithmeticSubstitutionSquareCapacity.
Print Assumptions ArithmeticSubstitutionSquareCapacity.capacity.
Print Assumptions ArithmeticSubstitutionSquareCapacity.from_bound.
