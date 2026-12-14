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
Module ArithmeticSourceBinderTrip.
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

Record trip G e a b s u v w:=Trip {
 grant:derives G (ArithmeticSourceBinderLayout.grant e a b s);
 domain_at:index u=ArithmeticSourceBinderSchedule.domain_end (index a) s;
 extended_at:index v=ArithmeticSourceBinderSchedule.extend_to (index a) s;
 body_at:index w=ArithmeticSourceBinderSchedule.body_end (index a) s;
 domain_paid:derives G (funded e u);
 extension_paid:derives G (funded e v);
 body_paid:derives G (funded e w)}.
Arguments grant {_ _ _ _ _ _ _ _}.
Arguments domain_at {_ _ _ _ _ _ _ _}.
Arguments extended_at {_ _ _ _ _ _ _ _}.
Arguments body_at {_ _ _ _ _ _ _ _}.
Arguments domain_paid {_ _ _ _ _ _ _ _}.
Arguments extension_paid {_ _ _ _ _ _ _ _}.
Arguments body_paid {_ _ _ _ _ _ _ _}.
Lemma coordinate_rename k i s f:rename_term f (ArithmeticSourceBinderLayout.coordinate k i s)=ArithmeticSourceBinderLayout.coordinate k (rename_term f i) (rename_term f s).
Proof. destruct k;unfold ArithmeticSourceBinderLayout.coordinate,ArithmeticSourceBinderSchedule.domain_end,ArithmeticSourceBinderSchedule.extend_from,ArithmeticSourceBinderSchedule.extend_to,ArithmeticSourceBinderSchedule.body_from,ArithmeticSourceBinderSchedule.body_end;
 repeat first [rewrite ArithmeticTowerFixedIteration.advance_rename|progress cbn [rename_term]];reflexivity. Qed.
Definition act G J f e a b s u v w (m:ArithmeticSourceModelWitnesses.extends G J f) (T:trip G e a b s u v w):
 trip J (acted f e) (moved f a) (moved f b) (rename_term f s) (moved f u) (moved f v) (moved f w).
Proof. destruct T as [H I K L X Y Z];constructor.
 - pose proof (m _ H) as S;rewrite ArithmeticSourceBinderLayout.grant_rename in S;exact S.
 - cbn [moved index];rewrite I;apply (coordinate_rename ArithmeticSourceBinderLayout.DomainEnd).
 - cbn [moved index];rewrite K;apply (coordinate_rename ArithmeticSourceBinderLayout.ExtensionEnd).
 - cbn [moved index];rewrite L;apply (coordinate_rename ArithmeticSourceBinderLayout.BodyEnd).
 - pose proof (m _ X) as S;rewrite funded_rename in S;exact S.
 - pose proof (m _ Y) as S;rewrite funded_rename in S;exact S.
 - pose proof (m _ Z) as S;rewrite funded_rename in S;exact S.
Defined.
Definition open_trip G e a b s B (H:derives G (ArithmeticSourceBinderLayout.grant e a b s))
 (C:forall J f u v w,ArithmeticSourceModelWitnesses.extends G J f->trip J (acted f e) (moved f a) (moved f b) (rename_term f s) u v w->
 derives J (rename_formula f B)):derives G B.
Proof.
 pose proof (ArithmeticSourceBinderLayout.fill _ _ _ _ _ H) as D;eapply ArithmeticSourceStageTriple.open_three;[eapply and_left;exact D|eapply and_left;eapply and_right;exact D|
 eapply and_left;do 2 eapply and_right;exact D|].
 intros J f u v w m E F K U V W;apply (C J f u v w m);constructor.
 - pose proof (m _ H) as S;rewrite ArithmeticSourceBinderLayout.grant_rename in S;exact S.
 - rewrite E;apply (coordinate_rename ArithmeticSourceBinderLayout.DomainEnd).
 - rewrite F;apply (coordinate_rename ArithmeticSourceBinderLayout.ExtensionEnd).
 - rewrite K;apply (coordinate_rename ArithmeticSourceBinderLayout.BodyEnd).
 - exact U.
 - exact V.
 - exact W.
Defined.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Section Steps.
Context {G e a b s u v w} (T:trip G e a b s u v w).
Definition segment:derives G (supplied e). Proof. get (grant T). Defined.
Definition space:derives G (room e). Proof. get (grant T). Defined.
Definition first:derives G (begins e a). Proof. get (grant T). Defined.
Definition last:derives G (ends e b). Proof. get (grant T). Defined.
Definition terminal:derives G (Le (ArithmeticSourceBinderSchedule.finish (index a) s) (index b)). Proof. get (grant T). Defined.
Definition final_index:derives G (Le (index b) (e 3)). Proof. eapply and_left;eapply and_left;exact last. Defined.
Definition stop k:derives G (Le (ArithmeticSourceBinderLayout.coordinate k (index a) s) (index b)).
Proof. eapply transitive;[eapply and_right;apply (ArithmeticSourceBinderLayout.ordered_point k)|exact terminal]. Defined.
Definition domain_begin:derives G (begins e (raised 256 u)).
Proof. eapply next;[exact segment|exact space|exact (domain_paid T)|];rewrite (domain_at T);eapply transitive;[exact (stop ArithmeticSourceBinderLayout.ExtensionStart)|exact final_index]. Defined.
Definition body_begin:derives G (begins e (raised 256 v)).
Proof. eapply next;[exact segment|exact space|exact (extension_paid T)|];rewrite (extended_at T);eapply transitive;[exact (stop ArithmeticSourceBinderLayout.BodyStart)|exact final_index]. Defined.
Definition end_room k (K:k<=2048):derives G (Le (ArithmeticTowerFixedIteration.advance k (index w)) (index b)).
Proof. rewrite (body_at T);eapply transitive;[apply (ArithmeticSourceBinderLayout.increase _ k 2048);exact K|exact terminal]. Defined.
Definition head_begin:derives G (begins e (raised 256 w)).
Proof. eapply next;[exact segment|exact space|exact (body_paid T)|];eapply transitive;[apply end_room;lia|exact final_index]. Defined.
Definition queries:derives G (Le (ArithmeticTermTowerBounds.iterate 256 (digit (raised 256 w))) (digit b)).
Proof. eapply (ArithmeticSourceWindowBudget.repeated 256 _ _ _ _ _ (index (raised 256 w)) (index b));[exact segment|
 change (derives G (Le (ArithmeticTowerFixedIteration.advance 512 (index w)) (index b)));apply end_room;lia|exact final_index|
 eapply and_left;eapply and_right;eapply and_left;exact head_begin|eapply and_left;eapply and_right;eapply and_left;exact last]. Defined.
End Steps.
End ArithmeticSourceBinderTrip.
Print Assumptions ArithmeticSourceBinderTrip.open_trip.
Print Assumptions ArithmeticSourceBinderTrip.queries.
