(** The original application rule when its normalized function has a
    non-lambda head. The domain/codomain grades come from the exposed
    product. Only its codomain is submitted to the typed worker row. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationClosure ArithmeticTypedSourceBetaRule ArithmeticRawSingleSubstitution
 ArithmeticExistingRawSubstitution ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticSubstitutionModelRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceNeutralTyping ArithmeticTypedSourceNeutralWorker ArithmeticTypedSourceNormalizationClosure
 ArithmeticTypedApplication ArithmeticWorkerTransportNeutral ArithmeticTypedSourceCompletedApplication ArithmeticTypedSourceApplicationClosure.
Module ArithmeticTypedSourceNeutralRule.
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
Module B:=ArithmeticTypedSourceSubstituteReadback.ArithmeticTypedSourceSubstituteReadback.
Module S:=ArithmeticTypedSourceSingletonReadback.ArithmeticTypedSourceSingletonReadback.
Module J:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Module K:=ArithmeticTypedSourceSortedWorker.ArithmeticTypedSourceSortedWorker.
Module T:=ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer.
Module L:=ArithmeticTypedSourceLeafPackets.ArithmeticTypedSourceLeafPackets.
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module R:=ArithmeticTypedSourceImageApplication.ArithmeticTypedSourceImageApplication.
Module E:=ArithmeticJointReadbackExport.ArithmeticJointReadbackExport.
Module U:=ArithmeticJointReadbackUniformApplication.ArithmeticJointReadbackUniformApplication.


Module A0:=ArithmeticTypedSourceApplicationReadback.ArithmeticTypedSourceApplicationReadback.
Module C0:=ArithmeticTypedSourceApplicationClosure.ArithmeticTypedSourceApplicationClosure.
Module N:=ArithmeticTypedSourceNeutralTyping.ArithmeticTypedSourceNeutralTyping.
Module W:=ArithmeticTypedSourceNeutralWorker.ArithmeticTypedSourceNeutralWorker.
Module O:=ArithmeticTypedSourceNormalizationClosure.ArithmeticTypedSourceNormalizationClosure.
Module H:=ArithmeticWorkerTransportNeutral.ArithmeticWorkerTransportNeutral.
Definition app q i j x:=binary TApp (H.head_term q i j) x.
Lemma head_rename q i j f:rename_term f (H.head_term q i j)=H.head_term q (rename_term f i) (rename_term f j).
Proof. destruct q;cbn [H.head_term];first [apply ArithmeticArgumentPruning.unary_rename|apply binary_rename]. Qed.
Lemma app_rename q i j x f:rename_term f (app q i j x)=app q (rename_term f i) (rename_term f j) (rename_term f x).
Proof. unfold app;rewrite binary_rename,head_rename;reflexivity. Qed.
Definition input mode P Q W0 R0 n D f u A Cc i j x df fi du ui z dom cod m w a av b bv s rank M:=
 And (conditions P) (And (conditions Q) (And (model W0 R0 (Succ W0)) (And (Le W0 (syntax_bound P)) (And (fact R0 (Succ W0) Substitute [Zero;u;Cc;s]) (And (R.values P n D f u A Cc (H.head_term mode i j) x df fi du ui z dom cod m w a av b bv) (And (C0.allowance P Q f u) (And (S.covers P Q) (And (L.fits (syntax_bound P) (B.scope_heads n u x Cc)) (And (L.fits (syntax_bound P) (B.scope_heads n x x cod)) (And (L.fits (worker_bound P) (S.heads n (B.limit n) u x)) (And (L.fits (worker_bound P) (S.heads n (B.limit n) x x)) (And (Le (B.limit n) (syntax_bound P)) (And (Le (B.limit n) (worker_bound P)) (And (Le (J.query J.Apply [rank;n;H.head_term mode i j;x;app mode i j x]) (worker_bound P)) (And (Le (query Typing [n;D;app mode i j x;M]) (normal_bound Q)) (And (Le (ArithmeticSubstitutionModelRecovery.size M) (syntax_bound P)) (And (Le (ArithmeticPolynomialWorkerScope.capacity M) (syntax_bound P)) (And (Le (ArithmeticFusedDomainQuotation.capacity M) (normal_bound P)) (And (Le (Succ n) M) (And (Le cod M) (And (Le x M) (Le (app mode i j x) M)))))))))))))))))))))).
Lemma input_rename mode P Q W0 R0 n D f u A Cc i j x df fi du ui z dom cod m w a av b bv s rank M rho:rename_formula rho (input mode P Q W0 R0 n D f u A Cc i j x df fi du ui z dom cod m w a av b bv s rank M)=input mode (rename_parameters rho P) (rename_parameters rho Q) (rename_term rho W0) (rename_term rho R0) (rename_term rho n) (rename_term rho D) (rename_term rho f) (rename_term rho u) (rename_term rho A) (rename_term rho Cc) (rename_term rho i) (rename_term rho j) (rename_term rho x) (rename_term rho df) (rename_term rho fi) (rename_term rho du) (rename_term rho ui) (rename_term rho z) (rename_term rho dom) (rename_term rho cod) (rename_term rho m) (rename_term rho w) (rename_term rho a) (rename_term rho av) (rename_term rho b) (rename_term rho bv) (rename_term rho s) (rename_term rho rank) (rename_term rho M).
Proof. unfold input,J.query,B.limit;cbn [rename_formula];rewrite !conditions_rename,model_rename,fact_rename,R.values_rename,
 ArithmeticTypedSourceBetaRule.allowance_rename,S.covers_rename,!ArithmeticTypedSourceLambda.fits_rename,!B.scope_heads_rename,!B.heads_rename,!ArithmeticVariableListBounds.limit_rename,invoke_rename,ArithmeticTypedSourceLambda.qt_rename,
 ArithmeticSubstitutionModelRecovery.size_rename,ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename.
 cbn [map rename_term];rewrite !head_rename,!app_rename;reflexivity. Qed.
Definition with_quote G mode P Q W0 R0 n D f u A Cc i j x df fi du ui z dom cod m w a av b bv s rank M q V e (H0:derives G (input mode P Q W0 R0 n D f u A Cc i j x df fi du ui z dom cod m w a av b bv s rank M))
 (WORK:derives G (W.value P q n D cod x b V)) (BV:derives G (Le V M)) (QC:derives G (read P (Succ n) cod e cod)):
 derives G (I.packet Q n D (binary TApp f u) s).
Proof.
 pose proof (and_left _ _ _ H0) as MP;pose proof (and_right _ _ _ H0) as H1.
 pose proof (and_left _ _ _ H1) as MQ;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as MR;pose proof (and_right _ _ _ H2) as H3.
 pose proof (and_left _ _ _ H3) as BM;pose proof (and_right _ _ _ H3) as H4.
 pose proof (and_left _ _ _ H4) as OS;pose proof (and_right _ _ _ H4) as H5.
 pose proof (and_left _ _ _ H5) as IH;pose proof (and_right _ _ _ H5) as H6.
 pose proof (and_left _ _ _ H6) as CA;pose proof (and_right _ _ _ H6) as H7.
 pose proof (and_left _ _ _ H7) as CS;pose proof (and_right _ _ _ H7) as H8.
 pose proof (and_left _ _ _ H8) as HS;pose proof (and_right _ _ _ H8) as H9.
 pose proof (and_left _ _ _ H9) as HNS;pose proof (and_right _ _ _ H9) as H10.
 pose proof (and_left _ _ _ H10) as HW;pose proof (and_right _ _ _ H10) as H11.
 pose proof (and_left _ _ _ H11) as HNW;pose proof (and_right _ _ _ H11) as H12.
 pose proof (and_left _ _ _ H12) as IO;pose proof (and_right _ _ _ H12) as H13.
 pose proof (and_left _ _ _ H13) as IW;pose proof (and_right _ _ _ H13) as H14.
 pose proof (and_left _ _ _ H14) as AQ;pose proof (and_right _ _ _ H14) as H15.
 pose proof (and_left _ _ _ H15) as TQ;pose proof (and_right _ _ _ H15) as H16.
 pose proof (and_left _ _ _ H16) as CG;pose proof (and_right _ _ _ H16) as H17.
 pose proof (and_left _ _ _ H17) as BS;pose proof (and_right _ _ _ H17) as H18.
 pose proof (and_left _ _ _ H18) as BQ;pose proof (and_right _ _ _ H18) as H19.
 pose proof (and_left _ _ _ H19) as BN;pose proof (and_right _ _ _ H19) as H20.
 pose proof (and_left _ _ _ H20) as BC;pose proof (and_right _ _ _ H20) as H21.
 pose proof (and_left _ _ _ H21) as BX;pose proof (and_right _ _ _ H21) as BA.

 pose proof (C0.inclusion _ _ _ _ _ MP CA) as IN.
 pose proof (and_left _ _ _ WORK) as SF;pose proof (and_right _ _ _ WORK) as ST.
 pose proof (and_right _ _ _ IH) as J1;pose proof (and_left _ _ _ J1) as RC;pose proof (and_right _ _ _ J1) as J2.
 pose proof (and_left _ _ _ J2) as IF;pose proof (and_right _ _ _ J2) as J3.
 pose proof (and_left _ _ _ J3) as IX;pose proof (and_right _ _ _ J3) as GR.
 pose proof (ArithmeticTypedApplication.neutral_worker G P mode rank n i j x MP AQ) as AP.
 assert (NN:derives G (normal P n (app mode i j x))).
 { eapply ArithmeticTypedApplication.neutral_normal;[exact MP|apply reflects;exact (field_bound _ _ _ _ _ 1 AP)|apply reflects;exact (field_bound _ _ _ _ _ 4 AP)|exact (I.normal_value _ _ _ _ _ _ _ _ _ IF)|exact (I.normal_value _ _ _ _ _ _ _ _ _ IX)]. }
 assert (BN0:derives G (Le n M)) by (eapply transitive;[apply successor_right,reflexive|exact BN]).
 eapply (O.close G Q M n D (binary TApp f u) s (app mode i j x) V b bv);[exact MQ| | |exact BN0|exact BA|exact BV| | | | | | |].
 - eapply transitive;[exact BS|eapply and_left;do 2 eapply and_right;exact IN].
 - eapply transitive;[exact BQ|do 3 eapply and_right;exact IN].
 - exact (T.numeric _ _ _ Natural _ IN (and_left _ _ _ (and_right _ _ _ GR))).
 - eapply A0.application;[exact MP|exact CA|exact (I.reading _ _ _ _ _ _ _ _ _ IF)|exact (I.reading _ _ _ _ _ _ _ _ _ IX)|exact AP].
 - eapply (B.classifier G P Q W0 R0 q n u Cc s x du w cod V);[|exact IO|exact IW].
   apply and_intro;[exact MP|apply and_intro;[exact CS|apply and_intro;[exact MR|apply and_intro;[exact BM|]]]].
   apply and_intro;[exact OS|apply and_intro;[exact HS|apply and_intro;[exact HW|apply and_intro;[exact (I.reading _ _ _ _ _ _ _ _ _ IX)|apply and_intro;[exact RC|exact SF]]]]].
 - eapply (N.application G P Q n D (H.head_term mode i j) x dom cod V a av b bv z ui e q M);[|exact CG|exact BN0|exact BC|exact BX].
   apply and_intro;[exact MP|apply and_intro;[exact MQ|apply and_intro;[exact IN|apply and_intro;[exact CS|]]]].
   apply and_intro;[exact (I.typed _ _ _ _ _ _ _ _ _ IF)|apply and_intro;[exact (I.typed _ _ _ _ _ _ _ _ _ IX)|apply and_intro;[exact GR|]]].
   apply and_intro;[exact (I.self _ _ _ _ _ _ _ _ _ IX)|apply and_intro;[exact QC|apply and_intro;[exact ST|apply and_intro;[exact SF|]]]].
   apply and_intro;[exact HNS|apply and_intro;[exact HNW|apply and_intro;[exact IO|apply and_intro;[exact IW|]]]].
   eapply transitive;[|exact TQ];repeat first [apply reflexive|exact BV|apply pair_monotone].
 - exact (T.auxiliary _ _ _ Normal _ IN NN).
 - exact (T.auxiliary _ _ _ Typing _ IN (and_left _ _ _ ST)).
 - exact (T.auxiliary _ _ _ Normal _ IN (and_right _ _ _ ST)).
Defined.
Definition from_value G mode P Q W0 R0 n D f u A Cc i j x df fi du ui z dom cod m w a av b bv s rank M q V (H0:derives G (input mode P Q W0 R0 n D f u A Cc i j x df fi du ui z dom cod m w a av b bv s rank M))
 (WORK:derives G (W.value P q n D cod x b V)) (BV:derives G (Le V M)):
 derives G (I.packet Q n D (binary TApp f u) s).
Proof.
 pose proof (and_left _ _ _ H0) as MP.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H0)))))) as IH.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H0)))))))))))))))))) as BS.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H0))))))))))))))))))) as BQ.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H0)))))))))))))))))))) as BN.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H0))))))))))))))))))))) as BC.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ IH)))) as GR.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ GR))))) as NC.
 pose proof (O.quote G P M (Succ n) cod MP BS BQ BN BC NC) as QT.
 pose proof (renaming _ _ Datatypes.S H0) as PH;rewrite input_rename in PH.
 pose proof (renaming _ _ Datatypes.S WORK) as PW;rewrite W.value_rename in PW.
 pose proof (renaming _ _ Datatypes.S BV) as PV.
 eapply ex_elim;[exact QT|];unfold shift_formula;rewrite I.packet_rename,binary_rename.
 eapply with_quote;[relax PH|relax PW|relax PV|eapply and_right;apply here].
Defined.
Theorem application G mode P Q W0 R0 n D f u A Cc i j x df fi du ui z dom cod m w a av b bv s rank M q (H0:derives G (input mode P Q W0 R0 n D f u A Cc i j x df fi du ui z dom cod m w a av b bv s rank M))
 (WORK:derives G (W.result P M q n D cod x b)):derives G (I.packet Q n D (binary TApp f u) s).
Proof.
 pose proof (renaming _ _ Datatypes.S H0) as PH;rewrite input_rename in PH.
 eapply ex_elim;[exact WORK|];unfold shift_formula;rewrite I.packet_rename,binary_rename.
 eapply from_value;[relax PH|eapply and_right;apply here|eapply and_left;apply here].
Qed.
End ArithmeticTypedSourceNeutralRule.
Print Assumptions ArithmeticTypedSourceNeutralRule.application.
