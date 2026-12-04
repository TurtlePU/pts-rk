(** Finish type formation, application congruence and beta equality at the
    worker outputs. All cases construct the source typing packet for the
    left endpoint, including the originally substituted classifier. *)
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
Module ArithmeticTypedSourceCompletedApplication.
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







Module A:=ArithmeticTypedSourceApplicationReadback.ArithmeticTypedSourceApplicationReadback.
Module C:=ArithmeticTypedSourceApplicationClosure.ArithmeticTypedSourceApplicationClosure.
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module E:=ArithmeticSourceEqualityPackets.ArithmeticSourceEqualityPackets.
Module B:=ArithmeticTypedSourceSubstituteReadback.ArithmeticTypedSourceSubstituteReadback.
Module S:=ArithmeticTypedSourceSingletonReadback.ArithmeticTypedSourceSingletonReadback.
Module J:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Module L:=ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Module R:=ArithmeticTypedSourceEqualityReadback.ArithmeticTypedSourceEqualityReadback.

Module N:=ArithmeticTypedSourceNormalizationClosure.ArithmeticTypedSourceNormalizationClosure.
Module K:=ArithmeticTypedSourceSortedWorker.ArithmeticTypedSourceSortedWorker.
Module F:=ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer.
Definition typing G P Q W O n D t u rawC s t0 arg C0 d f c v T0 g z r q Z
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q)) (MO:derives G (model W O (Succ W))) (BW:derives G (Le W (syntax_bound P)))
 (OS:derives G (fact O (Succ W) Substitute [Zero;u;rawC;s])) (NC:derives G (nat_value P g z))
 (RT:derives G (read P n t f t0)) (RU:derives G (read P n u d arg)) (RC:derives G (read P (Succ n) rawC c C0))
 (CA:derives G (C.allowance P Q t u)) (CS:derives G (S.covers P Q))
 (HS:derives G (L.fits (syntax_bound P) (B.scope_heads n u arg rawC)))
 (HH:derives G (L.fits (worker_bound P) (S.heads n (B.limit n) u arg)))
 (IO:derives G (Le (B.limit n) (syntax_bound P))) (IW:derives G (Le (B.limit n) (worker_bound P)))
 (AP:derives G (S.worker P J.Apply [r;n;t0;arg;v])) (SF:derives G (S.worker P J.SubstituteForm [q;Zero;n;C0;arg;T0]))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing P n D v T0)) (NV:derives G (normal P n v))
 (ST:derives G (K.sorted P n D T0 g))
 (CS0:derives G (Le (ArithmeticPolynomialWorkerScope.capacity Z) (syntax_bound Q)))
 (CQ:derives G (Le (ArithmeticFusedDomainQuotation.capacity Z) (normal_bound Q)))
 (BN:derives G (Le n Z)) (BV:derives G (Le v Z)) (BT:derives G (Le T0 Z)):
 derives G (I.packet Q n D (binary TApp t u) s).
Proof.
 pose proof (C.inclusion _ _ _ _ _ MP CA) as IN.
 eapply (N.close G Q Z n D (binary TApp t u) s v T0 g z);[exact MQ|exact CS0|exact CQ|exact BN|exact BV|exact BT| | | | | | |].
 - exact (F.numeric _ _ _ Natural _ IN NC).
 - eapply A.application;[exact MP|exact CA|exact RT|exact RU|exact AP].
 - eapply (B.classifier G P Q W O q n u rawC s arg d c C0 T0);[|exact IO|exact IW].
   apply and_intro;[exact MP|apply and_intro;[exact CS|apply and_intro;[exact MO|apply and_intro;[exact BW|]]]].
   apply and_intro;[exact OS|apply and_intro;[exact HS|apply and_intro;[exact HH|]]]. apply and_intro;[exact RU|apply and_intro;[exact RC|exact SF]].
 - exact (F.auxiliary _ _ _ Typing _ IN TY).
 - exact (F.auxiliary _ _ _ Normal _ IN NV).
 - exact (F.auxiliary _ _ _ Typing _ IN (and_left _ _ _ ST)).
 - exact (F.auxiliary _ _ _ Normal _ IN (and_right _ _ _ ST)).
Defined.
Theorem congruence G P Q W O n D f f' u u' A0 rawC s x y C0 c v T0 g z r q Z
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q)) (MO:derives G (model W O (Succ W))) (BW:derives G (Le W (syntax_bound P)))
 (OS:derives G (fact O (Succ W) Substitute [Zero;u;rawC;s])) (NC:derives G (nat_value P g z))
 (HF:derives G (E.equality_point P n D f f' (pi A0 rawC) x)) (HU:derives G (E.equality_point P n D u u' A0 y))
 (RC:derives G (read P (Succ n) rawC c C0)) (CA:derives G (C.allowance P Q f u)) (CR:derives G (C.allowance P Q f' u')) (CS:derives G (S.covers P Q))
 (HS:derives G (L.fits (syntax_bound P) (B.scope_heads n u (y 7) rawC))) (HH:derives G (L.fits (worker_bound P) (S.heads n (B.limit n) u (y 7))))
 (IO:derives G (Le (B.limit n) (syntax_bound P))) (IW:derives G (Le (B.limit n) (worker_bound P)))
 (AP:derives G (S.worker P J.Apply [r;n;x 7;y 7;v])) (SF:derives G (S.worker P J.SubstituteForm [q;Zero;n;C0;y 7;T0]))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing P n D v T0)) (NV:derives G (normal P n v))
 (ST:derives G (K.sorted P n D T0 g)) (CS0:derives G (Le (ArithmeticPolynomialWorkerScope.capacity Z) (syntax_bound Q)))
 (CQ:derives G (Le (ArithmeticFusedDomainQuotation.capacity Z) (normal_bound Q)))
 (BN:derives G (Le n Z)) (BV:derives G (Le v Z)) (BT:derives G (Le T0 Z)):
 derives G (E.equality Q n D (binary TApp f u) (binary TApp f' u') s).
Proof.
 eapply ArithmeticTypedSourceApplicationEquality.congruence;[exact MP|exact MQ|exact HF|exact HU| |exact CA|exact CR|exact AP].
 eapply (typing G P Q W O n D f u rawC s (x 7) (y 7) C0 (y 5) (x 5) c v T0 g z r q Z);[exact MP|exact MQ|exact MO|exact BW|exact OS|exact NC| | |exact RC|exact CA|exact CS|exact HS|exact HH|exact IO|exact IW|exact AP|exact SF|exact TY|exact NV|exact ST|exact CS0|exact CQ|exact BN|exact BV|exact BT].
 - eapply I.reading;eapply I.subject;eapply and_left;exact HF.
 - eapply I.reading;eapply I.subject;eapply and_left;exact HU.
Qed.
Theorem beta G P Q W O n D A0 U0 t T u arg d c a rawC C0 cc res s q qr v T0 g z Z
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q)) (MO:derives G (model W O (Succ W))) (BW:derives G (Le W (syntax_bound P)))
 (OS:derives G (fact O (Succ W) Substitute [Zero;u;rawC;s])) (OB:derives G (fact O (Succ W) Substitute [Zero;u;t;res]))
 (NC:derives G (nat_value P g z)) (RA:derives G (read P n A0 a U0)) (RT:derives G (read P (Succ n) t c T))
 (RU:derives G (read P n u d arg)) (RC:derives G (read P (Succ n) rawC cc C0))
 (CA:derives G (C.allowance P Q (lam A0 t) u)) (CS:derives G (S.covers P Q))
 (HS:derives G (L.fits (syntax_bound P) (B.scope_heads n u arg rawC))) (HB:derives G (L.fits (syntax_bound P) (B.scope_heads n u arg t)))
 (HH:derives G (L.fits (worker_bound P) (S.heads n (B.limit n) u arg)))
 (IO:derives G (Le (B.limit n) (syntax_bound P))) (IW:derives G (Le (B.limit n) (worker_bound P)))
 (SB:derives G (S.worker P J.SubstituteForm [q;Zero;n;T;arg;v])) (SF:derives G (S.worker P J.SubstituteForm [qr;Zero;n;C0;arg;T0]))
 (RH:derives G (Le (query ReadN [n;lam A0 t;lam_script a c;lam U0 T]) (normal_bound P)))
 (AH:derives G (Le (J.query J.Apply [Succ q;n;lam U0 T;arg;v]) (worker_bound P)))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing P n D v T0)) (NV:derives G (normal P n v)) (ST:derives G (K.sorted P n D T0 g))
 (CS0:derives G (Le (ArithmeticPolynomialWorkerScope.capacity Z) (syntax_bound Q))) (CQ:derives G (Le (ArithmeticFusedDomainQuotation.capacity Z) (normal_bound Q)))
 (BN:derives G (Le n Z)) (BV:derives G (Le v Z)) (BT:derives G (Le T0 Z)):
 derives G (E.equality Q n D (binary TApp (lam A0 t) u) res s).
Proof.
 eapply ArithmeticTypedSourceApplicationEquality.beta;[exact MP|exact MQ|exact MO|exact BW|exact OB|exact RA|exact RT|exact RU|exact SB|
 |exact CA|exact CS|exact RH|exact AH|exact HB|exact HH|exact IO|exact IW].
 eapply (typing G P Q W O n D (lam A0 t) u rawC s (lam U0 T) arg C0 d (lam_script a c) cc v T0 g z (Succ q) qr Z);
 [exact MP|exact MQ|exact MO|exact BW|exact OS|exact NC| |exact RU|exact RC|exact CA|exact CS|exact HS|exact HH|exact IO|exact IW| |exact SF|exact TY|exact NV|exact ST|exact CS0|exact CQ|exact BN|exact BV|exact BT].
 - eapply (ArithmeticReadbackConstructors.node _ LamNode);[exact (normal_model _ _ MP)|exact RA|exact RT|exact RH].
 - eapply ArithmeticHereditaryConstructors.apply_beta;[exact (worker_model _ _ MP)|exact SB|exact AH].
Qed.
End ArithmeticTypedSourceCompletedApplication.
Print Assumptions ArithmeticTypedSourceCompletedApplication.congruence.
Print Assumptions ArithmeticTypedSourceCompletedApplication.beta.
