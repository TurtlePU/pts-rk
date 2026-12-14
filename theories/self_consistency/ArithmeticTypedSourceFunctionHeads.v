(** A normalized operand of product type can expose only a variable, an
    application, or a lambda, by inversion of its genuine typing derivation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSortRule ArithmeticTypingLocalConstructors ArithmeticNormalConstructors ArithmeticReadbackConstructors ArithmeticNumericConstructors ArithmeticNormalEnvironmentBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBinderPackets ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackNodeCases ArithmeticReadbackLambdaCases ArithmeticNormalizedInversion ArithmeticRelativeHornActions ArithmeticNormalizedFacts.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductRead ArithmeticTypingInversion ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticNaturalFunctionality ArithmeticMaximumFunctionality.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceProductTyping.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticTypedSourceImageApplication.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationChildren ArithmeticTypedSourceHeadCases ArithmeticWorkerTransportNeutral.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceApplicationCases ArithmeticTypedSingleSetup.
Module ArithmeticTypedSourceFunctionHeads.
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
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Import ArithmeticTypedSourceBinderPackets.ArithmeticTypedSourceBinderPackets.
Inductive kind:=variable_case|application_case|lambda_case.
Definition mode k:=match k with variable_case=>Some ArithmeticWorkerTransportNeutral.VariableHead
 |application_case=>Some ArithmeticWorkerTransportNeutral.ApplicationHead|lambda_case=>None end.
Definition impossible_sort G P n D a U V (MP:derives G (conditions P)) (HT:derives G (typing P n D (sort a) (pi U V))):derives G Bot.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TSort _ _ _ _ _ n D (a) (pi U V) (normal_model G P MP) HT)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise.
 match goal with |-derives ?C _=>
 pose proof (ArithmeticRelativeHornArguments.argument C typing_sort (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (slot Typing) [Var 0;Var 1;sort (Var 2);sort (nc 0)] [n;D;sort a;pi U V] 3 eq_refl (here _ _)) as E end.
 cbn [nth] in E;unfold up,pi in E;rewrite binary_rename in E.
 eapply (ArithmeticTreeDeductions.unary_distinct _ TSort TPi);[discriminate|exact E].
Defined.
Definition support_sort G H P Q p lim (M:derives G (conditions (ArithmeticTypedSingleSetup.source H))):
 derives G (ArithmeticTypedSourceApplicationDispatch.support H P Q p (Some ArithmeticWorkerTransportNeutral.SortHead) lim).
Proof.
 pose proof (push 18 (bound (ArithmeticTypedSingleSetup.source H)) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;apply false_elim.
 eapply impossible_sort;[apply under;exact MM|].
 eapply ArithmeticTypedSourceImages.typed;eapply and_left;do 2 eapply and_right;eapply and_left;apply here.
Defined.
Definition impossible_product G P n D a b U V (MP:derives G (conditions P)) (HT:derives G (typing P n D (pi a b) (pi U V))):derives G Bot.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticTypingInversion.typing_invert G TPi _ _ _ _ _ n D (pair_term a b) (pi U V) (normal_model G P MP) HT)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise.
 match goal with |-derives ?C _=>
 pose proof (ArithmeticRelativeHornArguments.argument C typing_product (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
 (slot Typing) [Var 0;Var 1;pi (Var 2) (Var 3);sort (Var 10)] [n;D;pi a b;pi U V] 3 eq_refl (here _ _)) as E end.
 cbn [nth] in E;unfold up,pi in E;rewrite binary_rename in E.
 eapply (ArithmeticTreeDeductions.unary_distinct _ TSort TPi);[discriminate|exact E].
Defined.
Definition support_product G H P Q p lim (M:derives G (conditions (ArithmeticTypedSingleSetup.source H))):
 derives G (ArithmeticTypedSourceApplicationDispatch.support H P Q p (Some ArithmeticWorkerTransportNeutral.ProductHead) lim).
Proof.
 pose proof (push 18 (bound (ArithmeticTypedSingleSetup.source H)) G _ M) as MM;unfold raise in MM;rewrite conditions_rename in MM.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;apply false_elim.
 eapply impossible_product;[apply under;exact MM|].
 eapply ArithmeticTypedSourceImages.typed;eapply and_left;do 2 eapply and_right;eapply and_left;apply here.
Defined.
Theorem complete G H P Q p lim (M:derives G (conditions (ArithmeticTypedSingleSetup.source H)))
 (K:forall k,derives G (ArithmeticTypedSourceApplicationDispatch.support H P Q p (mode k) lim)):
 forall q,derives G (ArithmeticTypedSourceApplicationDispatch.support H P Q p q lim).
Proof. intros [[| | |]|];[apply support_sort;exact M|exact (K variable_case)|apply support_product;exact M|exact (K application_case)|exact (K lambda_case)]. Qed.
End ArithmeticTypedSourceFunctionHeads.
Print Assumptions ArithmeticTypedSourceFunctionHeads.complete.
