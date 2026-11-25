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
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomModels ArithmeticTowerDigitGrowth ArithmeticWorkerBodyRows ArithmeticHalvingDeductions ArithmeticHalvingOrder.
Module ArithmeticSourceBottomSegment.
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

Definition start (p:nat->term):=formulas [model (p 0) (p 1) (Succ (p 0));fact (p 1) (Succ (p 0)) Tree [p 2;ArithmeticTypedSourceTreeViews.bottom_claim (p 3)];
 ArithmeticTowerSyntax.segment (p 4) (p 5) (p 6) (p 7);Le (Add (ArithmeticTowerFixedIteration.advance 256 (p 8)) (p 2)) (p 4);Le (p 0) (Exp (p 8))].
Lemma start_rename p f:rename_formula f (start p)=start (acted f p).
Proof. unfold start;cbn [formulas rename_formula rename_term];rewrite model_rename,fact_rename,ArithmeticTowerRowSyntax.segment_rename,ArithmeticTowerFixedIteration.advance_rename;
 cbn [map];rewrite ArithmeticTypedSourceTreeViews.claim_rename;reflexivity. Qed.
Definition observation p i x:=And (Le x (p 5)) (ArithmeticBoundedDigits.digitF (p 7) (p 6) i x).
Lemma observation_rename p i x f:rename_formula f (observation p i x)=observation (acted f p) (rename_term f i) (rename_term f x).
Proof. unfold observation;cbn [rename_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity. Qed.
Definition completed (p:nat->term) x u y z:=match z with 8=>ArithmeticTowerFixedIteration.advance 256 (p 8)|9=>u|10=>y|11=>x|_=>p z end.
Local Ltac pull H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in pull K].
Definition indices G p (H:derives G (start p)):derives G (And (Le (p 8) (p 4)) (Le (ArithmeticTowerFixedIteration.advance 256 (p 8)) (p 4))).
Proof.
 assert (L:derives G (Le (ArithmeticTowerFixedIteration.advance 256 (p 8)) (p 4))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|pull H]).
 apply and_intro;[|exact L];eapply transitive;[|exact L].
 eapply right_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition checked G p x u y (cases:ArithmeticSourceTreeInduction.rule_cases ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient) (H:derives G (start p))
 (X:derives G (observation p (p 8) x)) (U:derives G (observation p (ArithmeticTowerFixedIteration.advance 256 (p 8)) u))
 (Y:derives G (observation p (p 4) y)):derives G Bot.
Proof.
 pose proof (indices G p H) as IL.
 assert (SG:derives G (ArithmeticTowerSyntax.segment (p 4) (p 5) (p 6) (p 7))) by (pull H).
 pose proof (ArithmeticTowerFixedIteration.repeated 256 _ _ _ _ _ _ _ _ SG (and_right _ _ _ IL) (and_right _ _ _ U) (and_right _ _ _ X)) as SU.
 pose proof (ArithmeticSourceModelWitnesses.carriers G x x (ArithmeticOrderDeductions.reflexive _ _)) as CX.
 assert (WX:derives G (Le (p 0) x)).
 { eapply transitive;[pull H|];exact (ArithmeticWorkerBodyRows.observed _ _ _ _ _ _ _ (ArithmeticTowerDigitGrowth.lower _ _ _ _ _ _ SG (and_left _ _ _ IL)) (and_right _ _ _ X)). }
 apply (ArithmeticSourceBottomModels.refute G (completed p x u y) cases);unfold ArithmeticSourceBottomModels.frame;cbn [completed formulas].
 repeat (apply and_intro;[first [exact SG|pull H|exact (and_right _ _ _ X)|exact (and_right _ _ _ U)|exact (and_right _ _ _ Y)|
 exact WX|exact (and_left _ _ _ X)|exact (and_left _ _ _ U)|exact (and_left _ _ _ Y)|
 eapply right_equality;[apply symmetry;exact SU|first [exact (and_left _ _ _ CX)|exact (and_right _ _ _ CX)]]|
 eapply transitive;[exact WX|eapply right_equality;[apply symmetry;exact SU|apply ArithmeticTermTowerBounds.increasing]]]|]);apply eq_reflexivity.
Defined.
Definition observe_at G p i B (H:derives G (start p)) (L:derives G (Le i (p 4)))
 (C:forall J f x,ArithmeticSourceModelWitnesses.extends G J f->derives J (observation (acted f p) (rename_term f i) x)->derives J (rename_formula f B)):derives G B.
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_digit G (p 4) (p 5) (p 6) (p 7) i B);[pull H|exact L|].
 intros J f x m V D;apply (C J f x m);apply and_intro;assumption.
Defined.
Definition with_last G p x u (cases:ArithmeticSourceTreeInduction.rule_cases ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient) (H:derives G (start p))
 (X:derives G (observation p (p 8) x)) (U:derives G (observation p (ArithmeticTowerFixedIteration.advance 256 (p 8)) u)):derives G Bot.
Proof.
 apply (observe_at G p (p 4) Bot H (ArithmeticOrderDeductions.reflexive _ _));intros J f y m Y.
 pose proof (m _ H) as HH;rewrite start_rename in HH;pose proof (m _ X) as XX;rewrite observation_rename in XX;
 pose proof (m _ U) as UU;rewrite observation_rename,ArithmeticTowerFixedIteration.advance_rename in UU.
 exact (checked J (acted f p) _ _ _ cases HH XX UU Y).
Defined.
Definition with_middle G p x (cases:ArithmeticSourceTreeInduction.rule_cases ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient) (H:derives G (start p))
 (X:derives G (observation p (p 8) x)):derives G Bot.
Proof.
 apply (observe_at G p (ArithmeticTowerFixedIteration.advance 256 (p 8)) Bot H (and_right _ _ _ (indices G p H)));intros J f u m U.
 pose proof (m _ H) as HH;rewrite start_rename in HH;pose proof (m _ X) as XX;rewrite observation_rename in XX;rewrite ArithmeticTowerFixedIteration.advance_rename in U.
 exact (with_last J (acted f p) _ _ cases HH XX U).
Defined.
Theorem at_start G p (cases:ArithmeticSourceTreeInduction.rule_cases ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient) (H:derives G (start p)):derives G Bot.
Proof.
 apply (observe_at G p (p 8) Bot H (and_left _ _ _ (indices G p H)));intros J f x m X.
 pose proof (m _ H) as HH;rewrite start_rename in HH;exact (with_middle J (acted f p) _ cases HH X).
Qed.
Definition args (w R c t h M b T q:term) (z:nat):=match z with 0=>w|1=>R|2=>c|3=>t|4=>h|5=>M|6=>b|7=>T|_=>q end.
Theorem from_segment G w R c t h M b T (cases:ArithmeticSourceTreeInduction.rule_cases ArithmeticSourcePacketWindow.template ArithmeticSourceBottomObservation.ambient)
 (MR:derives G (model w R (Succ w))) (F:derives G (fact R (Succ w) Tree [c;ArithmeticTypedSourceTreeViews.bottom_claim t]))
 (Sg:derives G (ArithmeticTowerSyntax.segment h M b T)) (H:derives G (ArithmeticHalvingDeductions.half w h)):derives G Bot.
Proof.
 pose proof (renaming _ _ S MR) as M0;rewrite model_rename in M0;pose proof (renaming _ _ S F) as FF;rewrite fact_rename in FF;cbn [map] in FF;rewrite ArithmeticTypedSourceTreeViews.claim_rename in FF.
 pose proof (renaming _ _ S Sg) as SS;rewrite ArithmeticTowerRowSyntax.segment_rename in SS;pose proof (renaming _ _ S H) as HH.
 eapply ex_elim;[exact (all_elim G _ h (closed G _ ArithmeticHalvingDeductions.total_all))|].
 match goal with |-derives ?J _=>assert (L:derives J (And (Le (Add (ArithmeticTowerFixedIteration.advance 256 (Var 0)) (shift_term c)) (shift_term h)) (Le (shift_term w) (Exp (Var 0))))) by
 (eapply ArithmeticSourceRootReserve.paid;[apply under;exact M0|apply under;exact FF|apply under;exact HH|eapply and_right;apply here]) end.
 apply (at_start _ (args (shift_term w) (shift_term R) (shift_term c) (shift_term t) (shift_term h) (shift_term M) (shift_term b) (shift_term T) (Var 0)) cases).
 unfold start;repeat (apply and_intro;[first [apply under;exact M0|apply under;exact FF|apply under;exact SS|eapply and_left;exact L|eapply and_right;exact L]|]);apply eq_reflexivity.
Qed.
End ArithmeticSourceBottomSegment.
Print Assumptions ArithmeticSourceBottomSegment.from_segment.
