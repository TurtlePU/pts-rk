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
From PTSrk.SelfConsistency Require Import ArithmeticSourceBottomSegment ArithmeticCutTreeBudget ArithmeticTowerDeductions ArithmeticCutCheckerTrace ArithmeticDoubleTowerDomain ArithmeticDomainSyntax ArithmeticSourceLeafRules ArithmeticSourceStructuralRules.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGradeWindow ArithmeticTypedSourceCanonicalRoot ArithmeticTypedSourceGradedTree ArithmeticSourceBetaWindow ArithmeticTypedSourceGradedApplicationWindow.
Module ArithmeticTypedSourceGradedCut.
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


Local Ltac get H:=first [exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Module FromCases.
Section Source.
Variable rules:ArithmeticSourceTreeInduction.rule_cases_with_prior ArithmeticTypedSourceGradeWindow.template ArithmeticSourceBottomObservation.ambient.
Definition at_point G p q O u y (P:derives G (ArithmeticTypedSourceCanonicalRoot.point p q O u y)):derives G Bot.
Proof.
 pose (a:=ArithmeticTypedSourceCanonicalRoot.fields p q O u y);pose proof (and_left _ _ _ P) as F.
 apply (ArithmeticSourceBottomModels.observed G a);[|exact F].
 unfold ArithmeticSourceBottomModels.covered_root.
 set (e:=ArithmeticSourceBottomObservation.environment (a 0) (a 1) (a 4) (a 5) (a 6) (a 7)).
 apply (and_left G _ (ArithmeticTypedSourceGradeWindow.covered e (a 2) (ArithmeticTypedSourceTreeViews.bottom_claim (a 3)))).
 apply (ArithmeticTypedSourceGradedTree.tree_with G e (a 2) (ArithmeticTypedSourceTreeViews.bottom_claim (a 3)) rules);[get F| |get F|exact (and_left _ _ _ (and_right _ _ _ P))].
 unfold ArithmeticSourceTreeInduction.assumptions,ArithmeticSourceBottomObservation.ambient;cbn [subst_formula];unfold ArithmeticSourceModelWitnesses.limit;rewrite ArithmeticTermTowerBounds.iterate_subst;apply eq_reflexivity.
Defined.
Definition segment G p (M:derives G (model (p 0) (p 1) (Succ (p 0)))) (T:derives G (fact (p 1) (Succ (p 0)) Tree [p 2;ArithmeticTypedSourceTreeViews.bottom_claim (p 3)]))
 (SG:derives G (ArithmeticTowerSyntax.segment (p 4) (p 5) (p 6) (p 7))) (H:derives G (ArithmeticHalvingDeductions.half (p 0) (p 4))):derives G Bot.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticTypedSourceCanonicalRoot.from_segment G p M T SG H)].
 exact (at_point _ (fun i=>up 4 (p i)) (Var 3) (Var 2) (Var 1) (Var 0) (here _ _)).
Defined.
Definition from_available G w R c t h (MR:derives G (model w R (Succ w)))
 (F:derives G (fact R (Succ w) Tree [c;ArithmeticTypedSourceTreeViews.bottom_claim t])) (H:derives G (ArithmeticHalvingDeductions.half w h))
 (AV:derives G (ArithmeticTowerSyntax.available h)):derives G Bot.
Proof.
 pose (f:=fun z=>3+z);pose proof (renaming _ _ f MR) as MM;rewrite model_rename in MM.
 pose proof (renaming _ _ f F) as FF;rewrite fact_rename in FF;cbn [map] in FF;rewrite ArithmeticTypedSourceTreeViews.claim_rename in FF.
 pose proof (renaming _ _ f H) as HH.
 eapply (ArithmeticQuantifierBlocks.eliminate_block 3);[|exact AV].
 eapply (segment _ (fun z=>nth z [up 3 w;up 3 R;up 3 c;up 3 t;up 3 h;Var 2;Var 1;Var 0] Zero));
 [apply under;exact MM|apply under;exact FF|apply here|apply under;exact HH].
Defined.
Theorem from_cut G w R c t (MR:derives G (model w R (Succ w)))
 (F:derives G (fact R (Succ w) Tree [c;ArithmeticTypedSourceTreeViews.bottom_claim t])) (D:derives G (ArithmeticCutTreeBudget.cut w)):derives G Bot.
Proof.
 rewrite ArithmeticCutTreeBudget.cut_shape in D.
 pose proof (renaming _ _ S MR) as MM;rewrite model_rename in MM;pose proof (renaming _ _ S F) as FF;rewrite fact_rename in FF;cbn [map] in FF;rewrite ArithmeticTypedSourceTreeViews.claim_rename in FF.
 eapply ex_elim;[exact D|];eapply from_available;[apply under;exact MM|apply under;exact FF|eapply and_left;apply here|
 eapply (ArithmeticTowerDeductions.exists_available _ 0);eapply and_right;apply here].
Qed.
Definition from_root G w R p (MR:derives G (model w R (Succ w)))
 (F:derives G (ArithmeticTypedSourceTreeViews.root w R p)) (D:derives G (ArithmeticCutTreeBudget.cut w)):derives G Bot.
Proof.
 pose proof (push 3 w G _ MR) as MM;unfold raise in MM;rewrite model_rename in MM.
 pose proof (push 3 w G _ D) as DD;unfold raise,ArithmeticCutTreeBudget.cut in DD;rewrite ArithmeticCutTreeBudget.at_value_rename in DD.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact F];eapply from_cut;[apply under;exact MM|eapply and_right;apply here|apply under;exact DD].
Defined.
Definition from_trace G (Wcut:derives G (ArithmeticDomainSyntax.domain_at ArithmeticDoubleTowerDomain.domain 0))
 (A:derives G (embed ArithmeticCheckerArithmetization.A)):derives G Bot.
Proof.
 pose proof (renaming _ _ S Wcut) as K;rewrite ArithmeticDomainSyntax.at_rename in K.
 eapply ex_elim;[exact (ArithmeticTypedSourceTreeViews.binary_root G A)|];eapply from_root;[eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|].
 apply under;change (derives (map (rename_formula S) G) (ArithmeticCutTreeBudget.at_value ArithmeticDoubleTowerDomain.domain (Var 1)));rewrite ArithmeticCutTreeBudget.at_var;exact K.
Defined.
(** The application rows use the bound derived from their function child. The beta row uses the grade written in the original source rule. *)
Theorem derive:derives [] ArithmeticCutCheckerTrace.consistency.
Proof.
 rewrite ArithmeticCutCheckerTrace.consistency_shape;apply all_intro,imp_intro,all_intro,imp_intro,imp_intro.
 eapply from_trace;[apply under,here|].
 eapply backward;[eapply ArithmeticCutCheckerTrace.matrix_equivalence;[apply under,here|]|apply here].
 apply assumption;cbn [In map];right;right;left;unfold shift_formula;rewrite ArithmeticDomainSyntax.at_rename;reflexivity.
Qed.
End Source.
End FromCases.
Section Workers.
Variable (App:ArithmeticTypedSourceGradedApplicationWindow.work) (Beta:ArithmeticSourceBetaWindow.work).
Local Abbreviation rules:=(ArithmeticTypedSourceGradedTree.cases App Beta).
Definition at_point:=FromCases.at_point rules.
Definition segment:=FromCases.segment rules.
Definition from_available:=FromCases.from_available rules.
Definition from_cut:=FromCases.from_cut rules.
Definition from_root:=FromCases.from_root rules.
Definition from_trace:=FromCases.from_trace rules.
Definition derive:=FromCases.derive rules.
End Workers.
End ArithmeticTypedSourceGradedCut.
Print Assumptions ArithmeticTypedSourceGradedCut.derive.
