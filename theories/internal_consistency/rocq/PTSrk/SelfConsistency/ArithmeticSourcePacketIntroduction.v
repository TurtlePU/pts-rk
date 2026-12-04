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
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketAccess.
From PTSrk.SelfConsistency Require Import ArithmeticSourceJudgmentFields ArithmeticSourceTreeInduction.
Module ArithmeticSourcePacketIntroduction.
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
Module Prefix:=ArithmeticTypedSourceImagePrefix.ArithmeticTypedSourceImagePrefix.
Module Images:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module Equal:=ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Module Models:=ArithmeticTypedModelSyntax.ArithmeticTypedModelSyntax.

Module W:=ArithmeticSourcePacketWindow.ArithmeticSourcePacketWindow.
Import ArithmeticSourcePacketAccess.ArithmeticSourcePacketAccess.

Import ArithmeticSourceJudgmentFields.ArithmeticSourceJudgmentFields.
Definition solves G b e c z C t u A:=forall J (f:nat->nat) (a:nat->term),
 (forall B,derives G B->derives J (rename_formula f B))->bound_fields J (acted f e) a->
 derives J (Le (Add (a 0) (rename_term f c)) (a 1))->derives J (W.stage (acted f e) a)->
 derives J (prefix (acted f e) a (rename_term f z) (rename_term f C))->
 derives J (value b (W.output a) (a 14) (a 15) (rename_term f t) (rename_term f u) (rename_term f A)).
Definition answer G b o e a z C t u A
 (PX:derives G (prefix e a (a 16) (a 17)))
 (E:derives G (Eq (claim o (a 16) (a 17) (a 18) (a 19) (a 20)) (claim b z C t u A)))
 (F:derives G (prefix e a z C)->derives G (value b (W.output a) (a 14) (a 15) t u A)):
 derives G (value o (W.output a) (a 14) (a 15) (a 18) (a 19) (a 20)).
Proof.
 destruct o,b.
 - destruct (ej_fields _ _ _ _ _ _ _ _ _ _ _ E) as [HZ [HC [HT [HU HA]]]].
   eapply (value_equal _ true);[apply symmetry;exact HT|apply symmetry;exact HU|apply symmetry;exact HA|].
   apply F;eapply prefix_equal;[exact HZ|exact HC|exact PX].
 - apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct _ ERefl CVar);[discriminate|exact E].
 - apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct _ CVar ERefl);[discriminate|exact E].
 - destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ E) as [HZ [HC [HT HA]]].
   eapply (value_equal _ false);[apply symmetry;exact HT|apply eq_reflexivity|apply symmetry;exact HA|].
   apply F;eapply prefix_equal;[exact HZ|exact HC|exact PX].
Defined.
Definition close G b e c z C t u A (F:solves G b e c z C t u A):
 derives G (W.covered e c (claim b z C t u A)).
Proof.
 unfold W.covered;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold W.inspect;apply imp_intro,imp_intro,and_intro;apply imp_intro.
 all:let f:=constr:(fun i=>21+i) in
 let ev:=constr:(acted f e) in
 let use:=ltac:(apply F;[intros;do 3 apply under;apply push;assumption|
 intros i K;do 3 apply under;apply ArithmeticClauseAssignments.variable_bound;exact K|do 2 apply under;apply here|
 apply under;eapply and_left;apply here|assumption]) in
 lazymatch goal with
 | |-derives ?J (Images.packet _ _ _ _ _)=>apply (answer J b false ev Var (up 21 z) (up 21 C) (up 21 t) (up 21 u) (up 21 A));
   [apply under;eapply and_right;apply here|unfold up;rewrite <-claim_rename;apply here|intro P;use]
 | |-derives ?J (Equal.equality _ _ _ _ _ _)=>apply (answer J b true ev Var (up 21 z) (up 21 C) (up 21 t) (up 21 u) (up 21 A));
   [apply under;eapply and_right;apply here|unfold up;rewrite <-claim_rename;apply here|intro P;use]
 end.
Defined.
Definition context_case G e c z C:derives G (W.covered e c (cj z C)).
Proof.
 unfold W.covered;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold W.inspect;apply imp_intro,imp_intro,and_intro;apply imp_intro,false_elim.
 all:unfold up,cj;rewrite ArithmeticArgumentPruning.unary_rename;unfold acted.
 - eapply (ArithmeticTreeDeductions.unary_distinct _ CVar GEmpty);[discriminate|apply here].
 - eapply (ArithmeticTreeDeductions.unary_distinct _ ERefl GEmpty);[discriminate|apply here].
Defined.
End ArithmeticSourcePacketIntroduction.
Print Assumptions ArithmeticSourcePacketIntroduction.close.
Print Assumptions ArithmeticSourcePacketIntroduction.context_case.
