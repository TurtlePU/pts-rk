(** Application congruence from typed-worker rows at the actual annotated
    domain level. Prepare source substitution and quotation in a fresh
    checker after the worker returns. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackExport ArithmeticJointReadbackOutputPackage
 ArithmeticJointReadbackInitialSetup ArithmeticJointReadbackInitialApplication ArithmeticJointReadbackResources
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData ArithmeticJointReadbackUniformApplication ArithmeticReadbackWitness
 ArithmeticRelativeModelCarrier ArithmeticTypedSourceTransfer ArithmeticHereditaryFacts ArithmeticHereditaryProgram.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTypedSourceApplicationReadback ArithmeticRawReadbackPackage
 ArithmeticRawSingleModelSyntax ArithmeticRawSingleModels ArithmeticHereditaryCarrier ArithmeticJointReadbackReplacementInput
 ArithmeticJointReadbackUniformReplacement ArithmeticElementaryReadbackNaturality ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceClassifierReadback ArithmeticEnvironmentQuotationModels
 ArithmeticConstructedSingleReadback ArithmeticSingleReadbackOutput ArithmeticSingleReadbackInput ArithmeticNormalEnvironmentBounds
 ArithmeticHereditaryConstructors ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceSingletonReadback ArithmeticTypedSourceSubstitutionExposure
 ArithmeticVariableListBounds ArithmeticElementaryIdentityModels ArithmeticIdentityModelSyntax ArithmeticIdentityEnvironmentSyntax
 ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds ArithmeticHereditaryCarrier
 ArithmeticTypedSourceLambda ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceSubstituteReadback ArithmeticTypedSourceNormalizationClosure
 ArithmeticTypedSourceSortedWorker ArithmeticTypedSourceImageApplication ArithmeticTypedSourceProductTyping
 ArithmeticTypedSourceImageBinders ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticTypedSourceApplicationClosure.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceEqualityReadback ArithmeticTypedSourceSubstituteReadback ArithmeticHereditaryConstructors ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationEquality ArithmeticTypedSourceSortedWorker
 ArithmeticTypedSourceNormalizationClosure ArithmeticSourceEqualityPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceCompletedApplication ArithmeticTypedSourcePairedWorker ArithmeticFusedWorkerStep.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceBetaRule ArithmeticTypedSourceImageApplication.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceWorkerTransfer ArithmeticTypedSourceWorkerSelection
 ArithmeticTypedSourceLambdaHeadRule ArithmeticTypedSourceNeutralRule ArithmeticTypedSourceNeutralEquality
 ArithmeticTypedSingleSetup ArithmeticIdentityReplaceSetup ArithmeticFusedWorkerRow ArithmeticFusedWorkerStep
 ArithmeticFusedDataEnvironment ArithmeticTypedSourceNeutralWorker ArithmeticWorkerTransportNeutral ArithmeticSubstitutionModelRecovery.
Module ArithmeticTypedSourceSuppliedApplication.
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







Module S0:=ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup.
Module W:=ArithmeticFusedWorkerRow.ArithmeticFusedWorkerRow.
Module F:=ArithmeticFusedWorkerStep.ArithmeticFusedWorkerStep.
Module K:=ArithmeticFusedDataEnvironment.ArithmeticFusedDataEnvironment.
Module G0:=ArithmeticTypedSourceWorkerSelection.ArithmeticTypedSourceWorkerSelection.
Module V0:=ArithmeticTypedSourceWorkerTransfer.ArithmeticTypedSourceWorkerTransfer.
Module X:=ArithmeticTypedSourceImageApplication.ArithmeticTypedSourceImageApplication.
Module E:=ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module LA:=ArithmeticTypedSourceLambdaHeadRule.ArithmeticTypedSourceLambdaHeadRule.
Module NA:=ArithmeticTypedSourceNeutralRule.ArithmeticTypedSourceNeutralRule.
Module NE:=ArithmeticTypedSourceNeutralEquality.ArithmeticTypedSourceNeutralEquality.
Module C:=ArithmeticTypedSourceApplicationClosure.ArithmeticTypedSourceApplicationClosure.
Module S:=ArithmeticTypedSourceSingletonReadback.ArithmeticTypedSourceSingletonReadback.
Module B:=ArithmeticTypedSourceSubstituteReadback.ArithmeticTypedSourceSubstituteReadback.
Module L:=ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Module J:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Module H:=ArithmeticWorkerTransportNeutral.ArithmeticWorkerTransportNeutral.
Definition common H0 P Q W0 R0 u B0 s:=And (S0.conditions H0)
 (And (V0.extension (S0.target H0) P)
 (And (V0.T.includes (S0.source H0) P) (And (conditions Q)
 (And (model W0 R0 (Succ W0)) (And (Le W0 (syntax_bound P)) (fact R0 (Succ W0) Substitute [Zero;u;B0;s])))))).
Definition lambda_room P Q n f u cod x M:=And (C.allowance P Q f u) (And (S.covers P Q) (And (L.fits (syntax_bound P) (B.scope_heads n u x cod)) (And (L.fits (worker_bound P) (S.heads n (B.limit n) u x)) (And (Le (B.limit n) (syntax_bound P)) (And (Le (B.limit n) (worker_bound P)) (And (Le (ArithmeticPolynomialWorkerScope.capacity M) (syntax_bound Q)) (And (Le (ArithmeticFusedDomainQuotation.capacity M) (normal_bound Q)) (Le n M)))))))).
Definition neutral_room mode P Q n D f u Cc i j x cod rank M:=And (C.allowance P Q f u) (And (S.covers P Q) (And (L.fits (syntax_bound P) (B.scope_heads n u x Cc)) (And (L.fits (syntax_bound P) (B.scope_heads n x x cod)) (And (L.fits (worker_bound P) (S.heads n (B.limit n) u x)) (And (L.fits (worker_bound P) (S.heads n (B.limit n) x x)) (And (Le (B.limit n) (syntax_bound P)) (And (Le (B.limit n) (worker_bound P)) (And (Le (J.query J.Apply [rank;n;H.head_term mode i j;x;NA.app mode i j x]) (worker_bound P)) (And (Le (query Typing [n;D;NA.app mode i j x;M]) (normal_bound Q)) (And (Le (ArithmeticSubstitutionModelRecovery.size M) (syntax_bound P)) (And (Le (ArithmeticPolynomialWorkerScope.capacity M) (syntax_bound P)) (And (Le (ArithmeticFusedDomainQuotation.capacity M) (normal_bound P)) (And (Le (Succ n) M) (And (Le cod M) (And (Le x M) (Le (NA.app mode i j x) M)))))))))))))))).
Definition lambda G H0 P Q W0 R0 n D f f2 u u2 A Cc Ann body x df fi du ui z dom cod m w a av b bv df2 du2 s J0 B0 M
 (BASE:derives G (common H0 P Q W0 R0 u Cc s))
 (CH:derives G (X.values (S0.source H0) n D f u A Cc (lam Ann body) x df fi du ui z dom cod m w a av b bv))
 (RF:derives G (read (S0.source H0) n f2 df2 (lam Ann body)))
 (RU:derives G (read (S0.source H0) n u2 du2 x))
 (B1:derives G (Le av (ArithmeticIdentityReplaceSetup.syntax_bound (S0.identity H0))))
 (ROW:derives G (W.row (S0.new_source H0) (S0.target H0) J0 B0 av))
 (DB:derives G (W.data J0 body cod (K.limit n D dom x)))
 (RB:derives G (F.reset_room (S0.target H0) B0 av n D body cod x))
 (HQ:derives G (F.guards (S0.target H0) B0 av n Ann body cod x))
 (DC:derives G (W.data J0 cod (sort b) (K.limit n D dom x)))
 (RC:derives G (F.reset_room (S0.target H0) B0 av n D cod (sort b) x))
 (BM:derives G (Le B0 M))
 (ROOM:derives G (lambda_room P Q n f u Cc x M))
 (RIGHT:derives G (C.allowance P Q f2 u2)):
 derives G (E.equality Q n D (binary TApp f u) (binary TApp f2 u2) s).
Proof.
 pose proof (and_left _ _ _ BASE) as MH. apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as NP;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as IN;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as MQ;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as OR;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as WN;pose proof (and_right _ _ _ BASE) as SU.
 pose proof (and_left _ _ _ (and_right _ _ _ NP)) as MP.
 pose proof (V0.images _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IN CH) as IH.
 pose proof (G0.lambda G H0 J0 B0 n D f u A Cc Ann body x df fi du ui z dom cod m w a av b bv MH CH B1 ROW DB DC RB RC HQ) as WORK.
 eapply (LA.congruence G P Q W0 R0 n D f u A Cc Ann body x df fi du ui z dom cod m w a av b bv s M av f2 u2 df2 du2).
 - apply and_intro;[exact MP|apply and_intro;[exact MQ|apply and_intro;[exact OR|apply and_intro;[exact WN|
     apply and_intro;[exact SU|apply and_intro;[exact IH|exact ROOM]]]]]].
 - eapply V0.paired;[exact NP|exact BM|exact WORK].
 - exact (V0.T.auxiliary _ _ _ ReadN _ IN RF).
 - exact (V0.T.auxiliary _ _ _ ReadN _ IN RU).
 - exact RIGHT.
Defined.
Definition neutral G mode H0 P Q W0 R0 n D f f2 u u2 A Cc i j x df fi du ui z dom cod m w a av b bv df2 du2 s J0 B0 M
 (BASE:derives G (common H0 P Q W0 R0 u Cc s))
 (CH:derives G (X.values (S0.source H0) n D f u A Cc (H.head_term mode i j) x df fi du ui z dom cod m w a av b bv))
 (RF:derives G (read (S0.source H0) n f2 df2 (H.head_term mode i j)))
 (RU:derives G (read (S0.source H0) n u2 du2 x))
 (B1:derives G (Le av (ArithmeticIdentityReplaceSetup.syntax_bound (S0.identity H0))))
 (ROW:derives G (W.row (S0.new_source H0) (S0.target H0) J0 B0 av))
 (HQ:derives G (Le (F.sub av n cod x B0) (worker_bound (S0.target H0))))
 (DC:derives G (W.data J0 cod (sort b) (K.limit n D dom x)))
 (RC:derives G (F.reset_room (S0.target H0) B0 av n D cod (sort b) x))
 (BM:derives G (Le B0 M))
 (ROOM:derives G (neutral_room mode P Q n D f u Cc i j x cod av M))
 (RIGHT:derives G (C.allowance P Q f2 u2)):
 derives G (E.equality Q n D (binary TApp f u) (binary TApp f2 u2) s).
Proof.
 pose proof (and_left _ _ _ BASE) as MH. apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as NP;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as IN;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as MQ;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as OR;apply and_right in BASE.
 pose proof (and_left _ _ _ BASE) as WN;pose proof (and_right _ _ _ BASE) as SU.
 pose proof (and_left _ _ _ (and_right _ _ _ NP)) as MP.
 pose proof (V0.images _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ IN CH) as IH.
 pose proof (G0.neutral G H0 J0 B0 n D f u A Cc (H.head_term mode i j) x df fi du ui z dom cod m w a av b bv MH CH B1 ROW DC RC HQ) as WORK.
 eapply (NE.congruence G mode P Q W0 R0 n D f u A Cc i j x df fi du ui z dom cod m w a av b bv s av M av f2 u2 df2 du2).
 - apply and_intro;[exact MP|apply and_intro;[exact MQ|apply and_intro;[exact OR|apply and_intro;[exact WN|
     apply and_intro;[exact SU|apply and_intro;[exact IH|exact ROOM]]]]]].
 - eapply V0.neutral;[exact NP|exact BM|exact WORK].
 - exact (V0.T.auxiliary _ _ _ ReadN _ IN RF).
 - exact (V0.T.auxiliary _ _ _ ReadN _ IN RU).
 - exact RIGHT.
Defined.
End ArithmeticTypedSourceSuppliedApplication.
Print Assumptions ArithmeticTypedSourceSuppliedApplication.lambda.
Print Assumptions ArithmeticTypedSourceSuppliedApplication.neutral.
