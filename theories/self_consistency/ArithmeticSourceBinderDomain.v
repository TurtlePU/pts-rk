From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticSourcePremiseInduction ArithmeticTypedSourceImagePrefix ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketWindow ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticWorkerBodyRows ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax ArithmeticNumeralDeductions ArithmeticProductComparison.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowBudget ArithmeticSourcePacketAccess ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImageContext ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLeafBudget ArithmeticNaturalHeadRecovery ArithmeticNaturalFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowLeaves ArithmeticSourceStructuralRules ArithmeticSourcePacketIntroduction ArithmeticSourceTreeInduction ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBottomReadback ArithmeticSourceJudgmentFields ArithmeticSourceRootReserve.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomObservation ArithmeticSourceModelWitnesses ArithmeticTypedSourceTreeViews.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomModels ArithmeticSourceModelWitnesses ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLocations ArithmeticSourceBinderSchedule.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageConstruction ArithmeticAdditionAssociativity ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageSelection ArithmeticGroundHornSyntax ArithmeticTypedSourceLambda.
From PTSrk.SelfConsistency Require Import ArithmeticSourceStageWitness.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderLayout ArithmeticSourceStageTriple.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderTrip ArithmeticSourceStageUse ArithmeticSourceCommonImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceBinderPass.
Module ArithmeticSourceBinderDomain.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.

Import ArithmeticClauseInvariant.ArithmeticClauseInvariant.

Import ArithmeticSourceLocations.ArithmeticSourceLocations.

Import ArithmeticSourceStageConstruction.ArithmeticSourceStageConstruction.

Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
(** The data fields are the old scope code, context, numerical scope, normalized context,
 successor scope code, both domains, both codomains, both bodies, the two
 sort codes and values, and the product sort code and value. *)
Definition basis b (e:nat->term) a s (p:nat->term):=formulas [
 model (e 0) (e 1) (Succ (e 0));fact (e 1) (Succ (e 0)) Natural [p 0;p 2];
 fact (e 1) (Succ (e 0)) Natural [p 4;Succ (p 2)];ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model a) (p 2) (p 1) (p 3);
 fact (e 1) (Succ (e 0)) Natural [p 11;p 12];fact (e 1) (Succ (e 0)) Natural [p 13;p 14];
 child ArithmeticSourcePacketWindow.template e s (ArithmeticSourcePacketAccess.claim b (p 0) (p 1) (p 5) (p 6) (sort (p 11)))].
Definition domain_pair b P (p:nat->term) U d i k j:=ArithmeticTypedSourceImages.pair P (p 2) (p 3) (p 5) (ArithmeticSourceCommonImages.rhs b (p 5) (p 6)) U d i k j (p 11) (p 12).
Definition extended e v (p:nat->term) U:=ArithmeticTypedSourceImagePrefix.prefix (e 0) (e 1) (at_model v) (Succ (p 2)) (ext (p 1) (p 5)) (ext (p 3) U).
Lemma sort_rename t f:rename_term f (sort t)=sort (rename_term f t). Proof. apply ArithmeticArgumentPruning.unary_rename. Qed.
Lemma ext_rename t u f:rename_term f (ext t u)=ext (rename_term f t) (rename_term f u). Proof. apply ArithmeticBinaryConstructors.binary_rename. Qed.
Lemma rhs_rename b t u f:rename_term f (ArithmeticSourceCommonImages.rhs b t u)=ArithmeticSourceCommonImages.rhs b (rename_term f t) (rename_term f u). Proof. destruct b;reflexivity. Qed.
Lemma pair_rename P n D x y U d i k j g v f:rename_formula f (ArithmeticTypedSourceImages.pair P n D x y U d i k j g v)=ArithmeticTypedSourceImages.pair
 (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f x) (rename_term f y) (rename_term f U)
 (rename_term f d) (rename_term f i) (rename_term f k) (rename_term f j) (rename_term f g) (rename_term f v).
Proof. unfold ArithmeticTypedSourceImages.pair,nat_value;cbn [rename_formula];rewrite fact_rename,!ArithmeticTypedSourceImages.image_rename,!sort_rename;reflexivity. Qed.
Lemma basis_rename b e a s p f:rename_formula f (basis b e a s p)=basis b (acted f e) (moved f a) (rename_term f s) (acted f p).
Proof. unfold basis;cbn [formulas rename_formula];rewrite model_rename,!fact_rename,ArithmeticTypedSourceImagePrefix.prefix_rename,at_model_rename,child_rename,ArithmeticSourcePacketAccess.claim_rename,sort_rename;reflexivity. Qed.
Lemma domain_pair_rename b P p U d i k j f:rename_formula f (domain_pair b P p U d i k j)=domain_pair b (rename_parameters f P) (acted f p) (rename_term f U) (rename_term f d) (rename_term f i) (rename_term f k) (rename_term f j).
Proof. unfold domain_pair;rewrite pair_rename,rhs_rename;reflexivity. Qed.
Lemma extended_rename e v p U f:rename_formula f (extended e v p U)=extended (acted f e) (moved f v) (acted f p) (rename_term f U).
Proof. unfold extended;rewrite ArithmeticTypedSourceImagePrefix.prefix_rename,at_model_rename,!ext_rename;reflexivity. Qed.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition open_domain G b0 e a b s u v w p B (T:ArithmeticSourceBinderTrip.trip G e a b s u v w) (D:derives G (basis b0 e a s p))
 (C:forall J f U da ia ea ja,ArithmeticSourceModelWitnesses.extends G J f->
 derives J (domain_pair b0 (at_model (moved f w)) (acted f p) U da ia ea ja)->
 derives J (extended (acted f e) (moved f v) (acted f p) U)->derives J (rename_formula f B)):derives G B.
Proof.
 assert (I:derives G (ArithmeticSourceEqualityPackets.equality (at_model u) (p 2) (p 3) (p 5) (ArithmeticSourceCommonImages.rhs b0 (p 5) (p 6)) (sort (p 11)))) by
 (eapply (ArithmeticSourceBinderPass.domain T);[get D|get D|get D]).
 eapply (ArithmeticSourceCommonImages.observe _ _ _ _ _ _ _ (p 12) _);[eapply (conditions_at G e);do 2 eapply and_left;exact (ArithmeticSourceBinderTrip.domain_paid T)|
 eapply (ArithmeticSourceStageUse.original G e u);[get D|exact (ArithmeticSourceBinderTrip.domain_paid T)|get D]|exact I|].
 intros J f U da ia ea ja m A;rewrite at_model_rename,rhs_rename in A.
 pose proof (ArithmeticSourceBinderTrip.act _ _ _ _ _ _ _ _ _ _ m T) as T1.
 pose proof (m _ D) as D1;rewrite basis_rename in D1.
 apply (C J f U da ia ea ja m).
 - unfold domain_pair;eapply ArithmeticSourceCommonImages.transport;[exact (ArithmeticSourceBinderPass.in_body T1)|exact A].
 - unfold extended;eapply (ArithmeticSourceBinderPass.extended T1);[get D1|get D1|exact A].
Defined.
End ArithmeticSourceBinderDomain.
Print Assumptions ArithmeticSourceBinderDomain.open_domain.
