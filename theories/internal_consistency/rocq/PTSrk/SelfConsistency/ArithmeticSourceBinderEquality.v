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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceImages ArithmeticSourceConversion ArithmeticSourceEqualityPackets ArithmeticSourcePacketAccess.
From PTSrk.SelfConsistency Require Import ArithmeticSourceCommonImages ArithmeticTypedSourceEqualityReadback ArithmeticReadbackConstructors ArithmeticNormalConstructors ArithmeticTypedSourceProductGrade ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceLambda.
Module ArithmeticSourceBinderEquality.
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

Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
Definition pi_read_heads n A B U V d e:=[query ReadA [n;pi A B;binary TPi d e;pi U V];query ReadN [n;pi A B;pi_script d e;pi U V]].
Definition pi_queries n D A A' B B' U V da ia ea db ib eb c:=
 pi_heads n D A B U V da db ia ib c++pi_read_heads n A' B' U V ea eb++
 [invoke Scope [n;sort c];query Typing [n;D;sort c;sort (nc 0)]]++ArithmeticTypedSourceLeafPackets.leaf_heads false n c.
Definition lam_queries n D A A' B t t' U V u da ia ea db ib dt it et a b av bv:=
 lam_heads n D A t U V u da dt ia it++pi_heads n D A B U V da db ia ib (ArithmeticTypedSourceProductGrade.ceiling a b)++
 [query ReadN [n;lam A' t';lam_script ea et;lam U u];head_limit (Succ av);
  invoke Maximum [Succ av;bv;Succ av];invoke Maximum [Succ av;bv;bv]].
Local Ltac head_paid H L:=eapply transitive;[|exact L];eapply ArithmeticTypedSourceLeafPackets.field;[exact H|solve [repeat first [apply ArithmeticTypedSourceLeafPackets.first|apply ArithmeticTypedSourceLeafPackets.later]]].
Local Ltac list_paid H L:=repeat (apply and_intro;[head_paid H L|]);apply eq_reflexivity.
Definition pi_read G P n A B U V d e (M:derives G (conditions P))
 (L:derives G (read P n A d U)) (R:derives G (read P (Succ n) B e V)) (Q:derives G (ArithmeticTypedSourceLeafPackets.fits (normal_bound P) (pi_read_heads n A B U V d e))):
 derives G (read P n (pi A B) (pi_script d e) (pi U V)).
Proof. pose proof (normal_model _ _ M) as H;eapply ArithmeticReadbackConstructors.atomic;[exact H| |eapply and_left;eapply and_right;exact Q].
 eapply (ArithmeticReadbackConstructors.node _ PiNode);[exact H|exact L|exact R|eapply and_left;exact Q]. Defined.
Definition product G P L n D A A' B B' U V da ia ea ja db ib eb jb a av b bv c cv
 (M:derives G (conditions P)) (WF:derives G (ArithmeticTypedSourceLeafPackets.wf P n D))
 (HA:derives G (ArithmeticTypedSourceImages.pair P n D A A' U da ia ea ja a av)) (HB:derives G (ArithmeticTypedSourceImages.pair P (Succ n) (ext D U) B B' V db ib eb jb b bv))
 (NC:derives G (nat_value P c cv)) (MX:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Maximum [Succ av;bv;cv]))
 (LS:derives G (Le L (syntax_bound P))) (LN:derives G (Le L (normal_bound P)))
 (Q:derives G (ArithmeticTypedSourceLeafPackets.fits L (pi_queries n D A A' B B' U V da ia ea db ib eb c))):
 derives G (ArithmeticSourceEqualityPackets.equality P n D (pi A B) (pi A' B') (sort c)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ HA)) as A0;pose proof (and_left _ _ _ (and_right _ _ _ HB)) as B0.
 pose proof (and_right _ _ _ (and_right _ _ _ HA)) as A1;pose proof (and_right _ _ _ (and_right _ _ _ HB)) as B1.
 assert (P0:derives G (ArithmeticTypedSourceImages.point P n D (pi A B) (sort c) (pi U V) (sort c) (pi_script da db) (pi_script ia ib)
   (ArithmeticTypedSourceLeafPackets.script false) (ArithmeticTypedSourceLeafPackets.script false) (nc 0) Zero)).
 { eapply ArithmeticTypedSourceImageBinders.product_point;[exact M|exact WF|eapply and_left;exact HA|eapply and_left;exact HB|exact NC|exact MX|exact A0|exact B0|
 list_paid Q LN|head_paid Q LS|head_paid Q LN|list_paid Q LN]. }
 eapply (ArithmeticTypedSourceEqualityReadback.at_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pi_script da db) (pi_script ea eb) (pi U V));[exact M|exact P0| |].
 - eapply ArithmeticTypedSourceImages.reading;eapply ArithmeticTypedSourceImages.subject;exact P0.
 - eapply pi_read;[exact M|eapply ArithmeticTypedSourceImages.reading;exact A1|eapply ArithmeticTypedSourceImages.reading;exact B1|list_paid Q LN].
Defined.
Definition abstraction G P L n D A A' B t t' U V da ia ea ja db ib avc av b bv w
 (M:derives G (conditions P)) (HA:derives G (ArithmeticTypedSourceImages.pair P n D A A' U da ia ea ja avc av))
 (HB:derives G (ArithmeticTypedSourceImages.image P (Succ n) (ext D U) B (sort b) V db ib))
 (NB:derives G (nat_value P b bv))
 (HT:derives G (ArithmeticSourceEqualityPackets.equality_point P (Succ n) (ext D U) t t' B w))
 (LS:derives G (Le L (syntax_bound P))) (LN:derives G (Le L (normal_bound P)))
 (Q:derives G (ArithmeticTypedSourceLeafPackets.fits L (lam_queries n D A A' B t t' U V (w 7) da ia ea db ib (w 5) (w 4) (w 8) avc b av bv))):
 derives G (ArithmeticSourceEqualityPackets.equality P n D (lam A t) (lam A' t') (pi A B)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ HA)) as A0;pose proof (and_right _ _ _ (and_right _ _ _ HA)) as A1.
 pose proof (and_left _ _ _ HT) as TL;pose proof (and_right _ _ _ HT) as TR.
 assert (P0:derives G (ArithmeticTypedSourceImages.packet P n D (lam A t) (pi A B))).
 { eapply ArithmeticTypedSourceImageBinders.construct;[exact M|eapply and_left;exact HA|exact NB|exact A0|exact HB|exact TL|
 list_paid Q LN|list_paid Q LN|head_paid Q LS|list_paid Q LS]. }
 eapply (ArithmeticTypedSourceEqualityReadback.at_scripts _ _ _ _ _ _ _ (lam U (w 7)) (lam_script da (w 5)) (lam_script ea (w 8)));[exact M|exact P0| |].
 - eapply (ArithmeticReadbackConstructors.node _ LamNode);[exact (normal_model _ _ M)|eapply ArithmeticTypedSourceImages.reading;exact A0|
 eapply ArithmeticTypedSourceImages.reading;eapply ArithmeticTypedSourceImages.subject;exact TL|head_paid Q LN].
 - eapply (ArithmeticReadbackConstructors.node _ LamNode);[exact (normal_model _ _ M)|eapply ArithmeticTypedSourceImages.reading;exact A1|eapply ArithmeticTypedSourceImages.reading;exact TR|head_paid Q LN].
Defined.
End ArithmeticSourceBinderEquality.
Print Assumptions ArithmeticSourceBinderEquality.product.
Print Assumptions ArithmeticSourceBinderEquality.abstraction.
