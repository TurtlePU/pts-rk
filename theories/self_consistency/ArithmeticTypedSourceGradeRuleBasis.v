(** The literal source-rule obligations shared by the ordinary and graded
    induction, and all rules that do not compute a classifier under a binder. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketWindow ArithmeticSourcePacketAccess ArithmeticSourceJudgmentFields ArithmeticSourcePacketIntroduction ArithmeticSourceTreeInduction ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceCanonicalUse ArithmeticTypedSourceCanonicalSyntax ArithmeticTermTowerBounds ArithmeticSourceStageConstruction ArithmeticSourceStructuralRules ArithmeticSourcePremiseInduction ArithmeticSourceModelWitnesses ArithmeticSourceBottomModels.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticTypedSourceGradeWindow ArithmeticTypedSourceGradeCases ArithmeticSourceCommonImages ArithmeticSourceEqualityPackets ArithmeticSourceLocations ArithmeticSourceStageUse ArithmeticSourceStageSelection ArithmeticTypedSourceGradeOrigins ArithmeticTypedSourceImageContext.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalFunctionality ArithmeticTypedSourceGradeUse ArithmeticTypedSourceLiteralGrade ArithmeticTypedSourceCanonicalGrade ArithmeticTypedSourceCanonicalRules ArithmeticTypedSourceVariableRank ArithmeticTypedSourceCanonicalStep ArithmeticTypedSourceRankedPrefix ArithmeticTypedSourceContextOrigin ArithmeticSourceWindowLeaves ArithmeticSourceWindowBudget ArithmeticSourceCommonImages.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceGradedLeaves ArithmeticSourceCutClosure ArithmeticSourceLeafRules ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticSourceLeafBudget.
Module ArithmeticTypedSourceGradeRuleBasis.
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

Local Abbreviation grade:=ArithmeticTypedSourceGradeCertificate.grade.
Local Abbreviation output:=ArithmeticSourcePacketWindow.output.
Local Abbreviation claim:=ArithmeticSourcePacketAccess.claim.
Local Abbreviation cap e c:= (Le (ArithmeticTermTowerBounds.iterate 177 c) (e 0)).

Local Abbreviation covered:=ArithmeticTypedSourceGradeWindow.covered.
Local Abbreviation template:=ArithmeticTypedSourceGradeWindow.template.
Local Abbreviation prefix:=ArithmeticSourcePacketAccess.prefix.
Local Abbreviation fields:=ArithmeticSourcePacketAccess.bound_fields.
Local Abbreviation stage:=ArithmeticSourcePacketWindow.stage.


Definition branch cl (shape:ArithmeticSourceTreeInduction.layout cl):=forall G e c cs,
 ArithmeticSourceTreeInduction.certificate G e->derives G (ArithmeticSourceStageConstruction.room e)->
 derives G (Eq (pair_term (ArithmeticSourceTreeInduction.judgment shape) (pair_term (ArithmeticSourceTreeInduction.rule_code shape) cs)) c)->
 derives G (source e c (ArithmeticSourceTreeInduction.judgment shape))->
 derives G (fact (e 1) (Succ (e 0)) Children [cs;codes (ArithmeticSourceTreeInduction.subgoals shape)])->
 derives G (ArithmeticClauseInvariant.tests cl)->
 derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate (e 1) (Succ (e 0))) (premises cl))->
 derives G (cap e c)->derives G (before (property ArithmeticSourcePacketWindow.template e) c)->
 derives G (forest template e cs (ArithmeticSourceTreeInduction.subgoals shape))->
 derives G (ArithmeticSourcePacketWindow.covered e c (ArithmeticSourceTreeInduction.judgment shape))->
 derives G (covered e c (ArithmeticSourceTreeInduction.judgment shape)).
Fixpoint at_clause k cs : ArithmeticSourceTreeInduction.layouts cs->Type:=match cs return ArithmeticSourceTreeInduction.layouts cs->Type with
 |nil=>fun _=>unit|cl::rest=>fun shapes=>match k with 0=>branch cl (fst shapes)|S n=>at_clause n rest (snd shapes) end end.
Definition duty k:=at_clause k ArithmeticCheckerRules.rules ArithmeticSourceTreeInduction.all_layouts.
Definition empty:duty 0. Proof. intros G e c cs M R E J CH X V CAP OLD F H;eapply ArithmeticTypedSourceGradeUse.context_case. Defined.
Definition extend:duty 1. Proof. intros G e c cs M R E J CH X V CAP OLD F H;eapply ArithmeticTypedSourceGradeUse.context_case. Defined.
Local Ltac literals:=intros G e c cs M R E J CH X V CAP OLD F H.
Definition sort_rule:duty 2.
Proof. literals;eapply (ArithmeticTypedSourceGradedLeaves.sorted G false e c (Var 0) (Var 1) (sort (Var 4)) (Var 4));[exact J|exact H]. Defined.
Definition product_rule:duty 4.
Proof. literals;eapply (ArithmeticTypedSourceGradedLeaves.sorted G false e c (Var 0) (Var 1) _ (Var 4));[exact J|exact H]. Defined.
Definition product_equal:duty 12.
Proof. literals;eapply (ArithmeticTypedSourceGradedLeaves.sorted G true e c (Var 0) (Var 1));[exact J|exact H]. Defined.
Definition variable:duty 3.
Proof. literals;eapply (ArithmeticTypedSourceGradedLeaves.variable G e c (Var 0) (Var 1) (Var 4) (Var 2) (Var 5) (Var 6));[
 exact M|exact R|exact CAP|exact OLD| | | |exact J|exact H].
 - eapply (ArithmeticSourceLeafRules.source_fact _ _ ArithmeticCheckerRules.rule_variable Natural [Var 0;Var 2] 0);[cbn;lia|reflexivity|exact V].
 - eapply (ArithmeticSourceLeafRules.source_fact _ _ ArithmeticCheckerRules.rule_variable Context [Var 2;Var 1] 1);[cbn;lia|reflexivity|exact V].
 - eapply (ArithmeticSourceLeafRules.source_fact _ _ ArithmeticCheckerRules.rule_variable Lookup [Var 1;Var 5;Var 6] 3);[cbn;lia|reflexivity|exact V].
Defined.
Definition reflexivity_rule:duty 8.
Proof. literals;eapply (ArithmeticTypedSourceGradeUse.inherit G true false e c cs (Var 0) (Var 1) _ _ (Var 4) (Var 4));[eapply ArithmeticSourceTreeInduction.children_below;exact E|exact CAP|eapply and_left;exact F]. Defined.
Definition symmetry_rule:duty 9.
Proof. literals;eapply (ArithmeticTypedSourceGradeUse.inherit G true true e c cs (Var 0) (Var 1) _ _ (Var 4) (Var 5));[eapply ArithmeticSourceTreeInduction.children_below;exact E|exact CAP|eapply and_left;exact F]. Defined.
Definition transitivity_rule:duty 10.
Proof. literals;eapply (ArithmeticTypedSourceGradeUse.inherit G true true e c cs (Var 0) (Var 1) _ _ (Var 4) (Var 5));[eapply ArithmeticSourceTreeInduction.children_below;exact E|exact CAP|eapply and_left;exact F]. Defined.
Definition conversion:duty 7.
Proof. literals;eapply (ArithmeticTypedSourceGradedLeaves.converted G false e c cs (Var 0) (Var 1) (Var 4) (Var 4) (Var 5) (Var 6) (Var 7) (Var 8));[
 exact M|eapply ArithmeticSourceTreeInduction.children_below;exact E| | |].
 - exact (ArithmeticTypedSourceLiteralGrade.grade_below G ArithmeticTypedSourceLiteralGrade.convert_type Var _ cs c c E (reflexive _ _)).
 - eapply (ArithmeticSourceLeafRules.source_fact _ _ ArithmeticCheckerRules.rule_conversion Natural [Var 7;Var 8] 5);[cbn;lia|reflexivity|exact V].
 - eapply ArithmeticTypedSourceGradeUse.old_child;[eapply ArithmeticTypedSourceGradeWindow.smaller;[eapply ArithmeticSourceTreeInduction.children_below;exact E|exact CAP]|eapply and_left;eapply and_right;exact F].
Defined.
Definition equality_conversion:duty 15.
Proof. literals;eapply (ArithmeticTypedSourceGradedLeaves.converted G true e c cs (Var 0) (Var 1) (Var 4) (Var 5) (Var 6) (Var 7) (Var 8) (Var 9));[
 exact M|eapply ArithmeticSourceTreeInduction.children_below;exact E| | |].
 - exact (ArithmeticTypedSourceLiteralGrade.grade_below G ArithmeticTypedSourceLiteralGrade.convert_equal Var _ cs c c E (reflexive _ _)).
 - eapply (ArithmeticSourceLeafRules.source_fact _ _ ArithmeticCheckerRules.rule_equality_conversion Natural [Var 8;Var 9] 6);[cbn;lia|reflexivity|exact V].
 - eapply ArithmeticTypedSourceGradeUse.old_child;[eapply ArithmeticTypedSourceGradeWindow.smaller;[eapply ArithmeticSourceTreeInduction.children_below;exact E|exact CAP]|eapply and_left;eapply and_right;exact F].
Defined.
End ArithmeticTypedSourceGradeRuleBasis.
Print Assumptions ArithmeticTypedSourceGradeRuleBasis.variable.
Print Assumptions ArithmeticTypedSourceGradeRuleBasis.equality_conversion.
Print Assumptions ArithmeticTypedSourceGradeRuleBasis.product_equal.
