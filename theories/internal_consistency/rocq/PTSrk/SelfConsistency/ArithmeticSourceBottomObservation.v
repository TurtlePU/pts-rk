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
Module ArithmeticSourceBottomObservation.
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

Definition environment w R h M b T z:=match z with 0=>w|1=>R|2=>ArithmeticSourceModelWitnesses.limit M|3=>h|4=>M|5=>b|_=>T end.
Definition ambient:=Eq (Var 2) (ArithmeticSourceModelWitnesses.limit (Var 4)).
Lemma rename_environment w R h M b T f k : acted f (environment w R h M b T) k=
 environment (rename_term f w) (rename_term f R) (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T) k.
Proof. destruct k as [|[|[|[|[|[|k]]]]]];try reflexivity;apply ArithmeticSourceModelWitnesses.limit_rename. Qed.
Definition witness_list (i k x y s R N T A v R' N' T' A' n D:term):=[i;k;x;y;s;R;N;T;A;v;R';N';T';A';n;D].
Definition nth_bound G V l (P:derives G (ArithmeticTypedSourceLeafPackets.fits V l)):forall z,derives G (Le (nth z l Zero) V).
Proof. revert P;induction l as [|v l IH];intros P [|z];first [apply ArithmeticOrderDeductions.zero|exact (and_left _ _ _ P)|exact (IH (and_right _ _ _ P) z)]. Defined.
Definition packet G P t (M:derives G (conditions P)) (K:derives G (ArithmeticTypedSourceImages.packet P Zero (atom GEmpty) t ArithmeticTypedSourceTreeViews.bottom_type)):derives G Bot.
Proof.
 pose proof (push 8 (bound P) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact K].
 match goal with |-derives (?B::?J) _=>pose proof (here J B) as F;pose proof (under J B _ MM) as H end.
 pose proof (ArithmeticTypedSourceImages.subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ F) as SX.
 pose proof (ArithmeticTypedSourceImages.classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ F) as AX.
 eapply ArithmeticBottomReadback.refute;[exact (original_model _ _ H)|exact (normal_model _ _ H)|
 eapply ArithmeticTypedSourceImages.reading;exact AX|eapply ArithmeticTypedSourceImages.normal_value;exact SX|eapply ArithmeticTypedSourceImages.typed;exact SX].
Defined.
Definition observe G w R h M b T c t i x y s R0 N0 U0 A0 v R1 N1 U1 A1
 (F:derives G (fact R (Succ w) Tree [c;ArithmeticTypedSourceTreeViews.bottom_claim t])) (MR:derives G (model w R (Succ w)))
 (SG:derives G (ArithmeticTowerSyntax.segment h M b T))
 (X:derives G (ArithmeticBoundedDigits.digitF T b i x)) (Y:derives G (ArithmeticBoundedDigits.digitF T b h y))
 (L:derives G (Le (Add i c) h)) (WX:derives G (Le w x))
 (SX:derives G (Le (ArithmeticTypedModelSyntax.syntax_limit s) x)) (NX:derives G (Le (ArithmeticTypedModelSyntax.normal_limit s) x))
 (WS:derives G (Le w s)) (OY:derives G (Le y v))
 (P0:derives G (conditions (ArithmeticTypedModelSyntax.instance s R0 N0 U0 A0))) (P1:derives G (conditions (ArithmeticTypedModelSyntax.instance v R1 N1 U1 A1)))
 (Fields:derives G (ArithmeticTypedSourceLeafPackets.fits (ArithmeticSourceModelWitnesses.limit M) (witness_list i h x y s R0 N0 U0 A0 v R1 N1 U1 A1 Zero (atom GEmpty))))
 (C:derives G (ArithmeticSourcePacketWindow.covered (environment w R h M b T) c (ArithmeticTypedSourceTreeViews.bottom_claim t))):derives G Bot.
Proof.
 pose (e:=environment w R h M b T);pose (a:=fun z=>nth z (witness_list i h x y s R0 N0 U0 A0 v R1 N1 U1 A1 Zero (atom GEmpty)) Zero).
 assert (Sg:derives G (ArithmeticSourcePacketWindow.stage e a)).
 { unfold ArithmeticSourcePacketWindow.stage;apply and_intro;[exact SG|apply and_intro;[apply ArithmeticOrderDeductions.reflexive|]].
   repeat first [exact X|exact Y|exact WX|exact SX|exact NX|exact OY|exact P0|exact P1|apply and_intro]. }
 assert (PX:derives G (ArithmeticSourcePacketAccess.prefix e a (nc 0) (atom GEmpty))).
 { apply and_intro;[exact (ArithmeticSourceRootReserve.zero _ _ _ _ _ MR F)|].
   apply ArithmeticTypedSourceImagePrefix.empty;[exact MR|exact P0|].
   eapply transitive;[exact (ArithmeticSourceRootReserve.empty_head _ _ _ _ _ _ F)|].
   eapply transitive;[exact WS|apply ArithmeticTypedModelSyntax.normal_cover]. }
 assert (B:ArithmeticSourcePacketAccess.bound_fields G e a) by (intros z _;exact (nth_bound _ _ _ Fields z)).
 assert (JB:derives G (Le (ArithmeticTypedSourceTreeViews.bottom_claim t) w)) by (apply reflects;exact (field_bound _ _ _ _ _ 1 F)).
 pose proof (ArithmeticSourceJudgmentFields.chosen G false e a (nc 0) (atom GEmpty) t t ArithmeticTypedSourceTreeViews.bottom_type B Sg JB) as Bounds.
 eapply packet;[exact P1|exact (ArithmeticSourcePacketAccess.extract G false e a c (nc 0) (atom GEmpty) t t ArithmeticTypedSourceTreeViews.bottom_type C Bounds L Sg PX)].
Defined.
End ArithmeticSourceBottomObservation.
Print Assumptions ArithmeticSourceBottomObservation.packet.
Print Assumptions ArithmeticSourceBottomObservation.observe.
