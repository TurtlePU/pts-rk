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
Module ArithmeticSourceStageConstruction.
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
Definition room (e:nat->term):=Le (ArithmeticSourceModelWitnesses.limit (e 4)) (e 2).
Definition at_digit (e:nat->term) i x:=ArithmeticBoundedDigits.digitF (e 6) (e 5) i x.
Definition funded e s:=And (ends e s) (And (Le (e 0) (digit s)) (Le (seed s) (digit s))).
Definition raised k s:=Location (ArithmeticTowerFixedIteration.advance k (index s)) (ArithmeticTermTowerBounds.iterate k (digit s)) (seed s) (raw s) (normal s) (worker s) (entry s).
Lemma room_rename e f:rename_formula f (room e)=room (acted f e).
Proof. unfold room;cbn [rename_formula];rewrite ArithmeticSourceModelWitnesses.limit_rename;reflexivity. Qed.
Lemma at_digit_rename e i x f:rename_formula f (at_digit e i x)=at_digit (acted f e) (rename_term f i) (rename_term f x).
Proof. apply ArithmeticBoundedDigitSubstitution.bounded_digit_rename. Qed.
Lemma funded_rename e s f:rename_formula f (funded e s)=funded (acted f e) (moved f s).
Proof. unfold funded;cbn [rename_formula];rewrite ends_rename;reflexivity. Qed.
Lemma raised_rename k s f:moved f (raised k s)=raised k (moved f s).
Proof. unfold moved,raised;cbn [index digit seed raw normal worker entry];rewrite ArithmeticTowerFixedIteration.advance_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition digit_equal G e i u v (H:derives G (Eq u v)) (D:derives G (at_digit e i u)):derives G (at_digit e i v).
Proof.
 pose proof (eq_subst G u v (at_digit (acted S e) (shift_term i) (Var 0))) as T.
 unfold at_digit,inst in T;rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_subst,!instantiate_shift_term in T.
 unfold acted in T;rewrite !instantiate_shift_term in T;exact (T H D).
Defined.
Definition fixed k G e i x (SG:derives G (supplied e)) (D:derives G (at_digit e i x))
 (L:derives G (Le (ArithmeticTowerFixedIteration.advance k i) (e 3))):
 derives G (at_digit e (ArithmeticTowerFixedIteration.advance k i) (ArithmeticTermTowerBounds.iterate k x)).
Proof.
 apply (ArithmeticSourceModelWitnesses.with_digit G (e 3) (e 4) (e 5) (e 6) (ArithmeticTowerFixedIteration.advance k i) _ SG L);intros J f y m Y YD.
 rewrite at_digit_rename,ArithmeticTowerFixedIteration.advance_rename,ArithmeticTermTowerBounds.iterate_rename;rewrite ArithmeticTowerFixedIteration.advance_rename in YD.
 pose proof (m _ SG) as S1;rewrite supplied_rename in S1;pose proof (m _ L) as L1;cbn [rename_formula] in L1;rewrite ArithmeticTowerFixedIteration.advance_rename in L1.
 pose proof (m _ D) as D1;rewrite at_digit_rename in D1.
 eapply digit_equal;[eapply ArithmeticTowerFixedIteration.repeated;[exact S1|exact L1|exact YD|exact D1]|exact YD].
Defined.
Definition upper G e i x (SG:derives G (supplied e)) (L:derives G (Le i (e 3))) (D:derives G (at_digit e i x)):derives G (Le x (e 4)).
Proof. eapply and_left;eapply ArithmeticTowerRowSyntax.node_value;[eapply ArithmeticTowerRowSyntax.segment_node;[exact SG|exact L]|exact D]. Defined.
Definition endpoint G e i x R N T A (SG:derives G (supplied e)) (K:derives G (room e)) (L:derives G (Le i (e 3)))
 (V:derives G (Le (e 0) x)) (D:derives G (at_digit e i x)) (P:derives G (ArithmeticSourceBottomModels.tables x R N T A)):
 derives G (funded e (Location i x x R N T A)).
Proof.
 pose proof (upper G e i x SG L D) as X;pose proof (transitive _ _ _ _ (ArithmeticSourceModelWitnesses.cap G (e 4)) K) as MC.
 assert (IC:derives G (Le i (e 2))) by (eapply transitive;[exact L|];eapply transitive;[eapply and_left;exact SG|exact MC]).
 pose proof (transitive _ _ _ _ X MC) as XC;pose proof (transitive _ _ _ _ (ArithmeticSourceModelWitnesses.storage _ _ _ X) K) as TC.
 apply and_intro;[apply and_intro;[|apply ArithmeticOrderDeductions.reflexive]|apply and_intro;[exact V|apply ArithmeticOrderDeductions.reflexive]].
 unfold observed,fields;cbn [index digit seed raw normal worker entry ArithmeticTypedSourceLeafPackets.fits formulas].
 apply and_intro;[exact L|apply and_intro;[exact D|apply and_intro;[get P|apply and_intro;[|apply eq_reflexivity]]]].
 repeat (apply and_intro;[first [exact IC|exact XC|apply (transitive G _ (ArithmeticTypedModelSyntax.storage x) _);[get P|exact TC]]|]);apply eq_reflexivity.
Defined.
Definition next G e s (SG:derives G (supplied e)) (K:derives G (room e)) (F:derives G (funded e s))
 (L:derives G (Le (ArithmeticTowerFixedIteration.advance 256 (index s)) (e 3))):derives G (begins e (raised 256 s)).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ F)) as OG.
 assert (DX:derives G (at_digit e (index s) (digit s))) by (get OG).
 pose proof (fixed 256 _ _ _ _ SG DX L) as DY;pose proof (upper _ _ _ _ SG L DY) as Y.
 pose proof (ArithmeticSourceModelWitnesses.carriers G (seed s) (digit s) (and_right _ _ _ (and_right _ _ _ F))) as CC.
 pose proof (transitive _ _ _ _ (ArithmeticSourceModelWitnesses.cap G (e 4)) K) as MC.
 assert (IC:derives G (Le (ArithmeticTowerFixedIteration.advance 256 (index s)) (e 2))) by (eapply transitive;[exact L|];eapply transitive;[eapply and_left;exact SG|exact MC]).
 pose proof (transitive _ _ _ _ Y MC) as YC.
 apply and_intro.
 - unfold observed;apply and_intro;[exact L|apply and_intro;[exact DY|apply and_intro;[get OG|apply and_intro;[|apply eq_reflexivity]]]].
   assert (V:derives G (ArithmeticTypedSourceLeafPackets.fits (e 2) (fields s))) by (get OG).
   apply and_intro;[exact IC|apply and_intro;[exact YC|do 2 eapply and_right;exact V]].
 - apply and_intro;[eapply transitive;[eapply and_left;eapply and_right;exact F|apply ArithmeticTermTowerBounds.increasing]|].
   apply and_intro;[eapply and_left;exact CC|apply and_intro;[eapply and_right;exact CC|apply eq_reflexivity]].
Defined.
Definition in_model G e i x B (SG:derives G (supplied e)) (K:derives G (room e)) (L:derives G (Le i (e 3)))
 (V:derives G (Le (e 0) x)) (D:derives G (at_digit e i x))
 (C:forall J f R N T A,ArithmeticSourceModelWitnesses.extends G J f->
  derives J (funded (acted f e) (Location (rename_term f i) (rename_term f x) (rename_term f x) R N T A))->
  derives J (rename_formula f B)):derives G B.
Proof.
 apply (ArithmeticSourceBottomModels.with_tables G x B);intros J f R N T A m Tables;apply (C J f R N T A m).
 pose proof (m _ SG) as SS;rewrite supplied_rename in SS;pose proof (m _ K) as KK;rewrite room_rename in KK.
 pose proof (m _ D) as DD;rewrite at_digit_rename in DD.
 eapply endpoint;[exact SS|exact KK|exact (m _ L)|exact (m _ V)|exact DD|exact Tables].
Defined.
End ArithmeticSourceStageConstruction.
Print Assumptions ArithmeticSourceStageConstruction.fixed.
Print Assumptions ArithmeticSourceStageConstruction.next.
Print Assumptions ArithmeticSourceStageConstruction.in_model.
