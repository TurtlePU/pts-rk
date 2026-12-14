(** Normalized application typing from its genuine codomain worker.
    Construct its ordinary substitution in the source model. Singleton
    readback then supplies the literal ReadN premise for that substitution
    required by the target typing rule. *)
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
Module ArithmeticTypedSourceNeutralTyping.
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

Definition input P Q n D f x A0 B0 V a av b bv z d c r:=
 And (conditions P) (And (conditions Q) (And (T.includes P Q) (And (S.covers P Q) (And (typing P n D f (pi A0 B0)) (And (typing P n D x A0) (And (ArithmeticTypedSourceProductTyping.components P n D A0 B0 z a av b bv) (And (read P n x d x) (And (read P (Succ n) B0 c B0) (And (K.sorted P n D V b) (And (S.worker P J.SubstituteForm [r;Zero;n;B0;x;V]) (And (L.fits (syntax_bound P) (B.scope_heads n x x B0)) (And (L.fits (worker_bound P) (S.heads n (B.limit n) x x)) (And (Le (B.limit n) (syntax_bound P)) (And (Le (B.limit n) (worker_bound P)) (Le (query Typing [n;D;binary TApp f x;V]) (normal_bound Q)))))))))))))))).
Lemma input_rename P Q n D f x A0 B0 V a av b bv z d c r rho:rename_formula rho (input P Q n D f x A0 B0 V a av b bv z d c r)=input (rename_parameters rho P) (rename_parameters rho Q) (rename_term rho n) (rename_term rho D) (rename_term rho f) (rename_term rho x) (rename_term rho A0) (rename_term rho B0) (rename_term rho V) (rename_term rho a) (rename_term rho av) (rename_term rho b) (rename_term rho bv) (rename_term rho z) (rename_term rho d) (rename_term rho c) (rename_term rho r).
Proof. unfold input,pi,S.worker,B.limit;cbn [rename_formula];
 rewrite !conditions_rename,T.includes_rename,S.covers_rename,!typing_rename,ArithmeticTypedSourceProductTyping.components_rename,!read_rename,K.sorted_rename,
 ArithmeticHereditaryFacts.fact_rename,!ArithmeticTypedSourceLambda.fits_rename,B.scope_heads_rename,B.heads_rename,!ArithmeticVariableListBounds.limit_rename,ArithmeticTypedSourceLambda.qt_rename;
 cbn [map rename_term];rewrite !binary_rename;reflexivity. Qed.
Definition with_script G P Q n D f x A0 B0 V a av b bv z d c r s h (H:derives G (input P Q n D f x A0 B0 V a av b bv z d c r))
 (SUB:derives G (S.raw P Substitute [Zero;x;B0;s])) (RD:derives G (read Q n s h V)):
 derives G (typing Q n D (binary TApp f x) V).
Proof.
 pose proof (and_left _ _ _ H) as MP;pose proof (and_right _ _ _ H) as H1.
 pose proof (and_left _ _ _ H1) as MQ;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as IN;pose proof (and_right _ _ _ H2) as H3.
 pose proof (and_left _ _ _ H3) as COV;pose proof (and_right _ _ _ H3) as H4.
 pose proof (and_left _ _ _ H4) as FUN;pose proof (and_right _ _ _ H4) as H5.
 pose proof (and_left _ _ _ H5) as ARG;pose proof (and_right _ _ _ H5) as H6.
 pose proof (and_left _ _ _ H6) as FORM;pose proof (and_right _ _ _ H6) as H7.
 pose proof (and_left _ _ _ H7) as SX;pose proof (and_right _ _ _ H7) as H8.
 pose proof (and_left _ _ _ H8) as SB;pose proof (and_right _ _ _ H8) as H9.
 pose proof (and_left _ _ _ H9) as ST;pose proof (and_right _ _ _ H9) as H10.
 pose proof (and_left _ _ _ H10) as SF;pose proof (and_right _ _ _ H10) as H11.
 pose proof (and_left _ _ _ H11) as QS;pose proof (and_right _ _ _ H11) as H12.
 pose proof (and_left _ _ _ H12) as QH;pose proof (and_right _ _ _ H12) as H13.
 pose proof (and_left _ _ _ H13) as OB;pose proof (and_right _ _ _ H13) as H14.
 pose proof (and_left _ _ _ H14) as OW;pose proof (and_right _ _ _ H14) as QT.

 pose proof (and_left _ _ _ FORM) as NA;pose proof (and_right _ _ _ FORM) as FO1.
 pose proof (and_left _ _ _ FO1) as NB;pose proof (and_right _ _ _ FO1) as FO2.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ FO2))) as TP.
 eapply (ArithmeticTypingLocalConstructors.application G (syntax_bound Q) (normal_bound Q) (syntax_table Q) (normal_table Q) n D f x A0 B0 V d x a av b bv h s);
 [exact (normal_model _ _ MQ)|exact (original_model _ _ MQ)|exact (T.auxiliary _ _ _ Typing _ IN FUN)|
 exact (T.auxiliary _ _ _ Typing _ IN ARG)|exact (T.auxiliary _ _ _ Typing _ IN ARG)|
 exact (T.auxiliary _ _ _ Typing _ IN (and_left _ _ _ TP))|exact (T.auxiliary _ _ _ Typing _ IN (and_right _ _ _ TP))|
 exact (T.auxiliary _ _ _ Typing _ IN (and_left _ _ _ ST))|exact (T.auxiliary _ _ _ Normal _ IN (and_right _ _ _ ST))|
 exact (T.auxiliary _ _ _ ReadN _ IN SX)|exact RD|exact (T.numeric _ _ _ Natural _ IN NA)|exact (T.numeric _ _ _ Natural _ IN NB)|
 exact (T.numeric _ _ _ Substitute _ IN SUB)|exact QT].
Defined.
Definition with_substitution G P Q n D f x A0 B0 V a av b bv z d c r s (H:derives G (input P Q n D f x A0 B0 V a av b bv z d c r))
 (SUB:derives G (S.raw P Substitute [Zero;x;B0;s])):derives G (typing Q n D (binary TApp f x) V).
Proof.
 pose proof (and_left _ _ _ H) as MP;pose proof (and_right _ _ _ H) as H1.
 pose proof (and_left _ _ _ H1) as MQ;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as IN;pose proof (and_right _ _ _ H2) as H3.
 pose proof (and_left _ _ _ H3) as COV;pose proof (and_right _ _ _ H3) as H4.
 pose proof (and_left _ _ _ H4) as FUN;pose proof (and_right _ _ _ H4) as H5.
 pose proof (and_left _ _ _ H5) as ARG;pose proof (and_right _ _ _ H5) as H6.
 pose proof (and_left _ _ _ H6) as FORM;pose proof (and_right _ _ _ H6) as H7.
 pose proof (and_left _ _ _ H7) as SX;pose proof (and_right _ _ _ H7) as H8.
 pose proof (and_left _ _ _ H8) as SB;pose proof (and_right _ _ _ H8) as H9.
 pose proof (and_left _ _ _ H9) as ST;pose proof (and_right _ _ _ H9) as H10.
 pose proof (and_left _ _ _ H10) as SF;pose proof (and_right _ _ _ H10) as H11.
 pose proof (and_left _ _ _ H11) as QS;pose proof (and_right _ _ _ H11) as H12.
 pose proof (and_left _ _ _ H12) as QH;pose proof (and_right _ _ _ H12) as H13.
 pose proof (and_left _ _ _ H13) as OB;pose proof (and_right _ _ _ H13) as H14.
 pose proof (and_left _ _ _ H14) as OW;pose proof (and_right _ _ _ H14) as QT.

 assert (SR:derives G (A.readable Q n s V)).
 { eapply (B.classifier G P Q (syntax_bound P) (syntax_table P) r n x B0 s x d c B0 V);[|exact OB|exact OW].
   apply and_intro;[exact MP|apply and_intro;[exact COV|apply and_intro;[exact (original_model _ _ MP)|apply and_intro;[apply reflexive|]]]].
   apply and_intro;[exact SUB|apply and_intro;[exact QS|apply and_intro;[exact QH|apply and_intro;[exact SX|apply and_intro;[exact SB|exact SF]]]]]. }
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite input_rename in PH.
 pose proof (renaming _ _ Datatypes.S SUB) as PS;unfold S.raw in PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 eapply ex_elim;[exact SR|];unfold shift_formula;rewrite typing_rename,binary_rename.
 eapply with_script;[relax PH|relax PS|eapply and_right;apply here].
Defined.
Theorem application G P Q n D f x A0 B0 V a av b bv z d c r M (H:derives G (input P Q n D f x A0 B0 V a av b bv z d c r))
 (C:derives G (Le (ArithmeticSubstitutionModelRecovery.size M) (syntax_bound P)))
 (BN:derives G (Le n M)) (BT:derives G (Le B0 M)) (BX:derives G (Le x M)):derives G (typing Q n D (binary TApp f x) V).
Proof.
 pose proof (and_left _ _ _ H) as MP;pose proof (and_right _ _ _ H) as H1.
 pose proof (and_left _ _ _ H1) as MQ;pose proof (and_right _ _ _ H1) as H2.
 pose proof (and_left _ _ _ H2) as IN;pose proof (and_right _ _ _ H2) as H3.
 pose proof (and_left _ _ _ H3) as COV;pose proof (and_right _ _ _ H3) as H4.
 pose proof (and_left _ _ _ H4) as FUN;pose proof (and_right _ _ _ H4) as H5.
 pose proof (and_left _ _ _ H5) as ARG;pose proof (and_right _ _ _ H5) as H6.
 pose proof (and_left _ _ _ H6) as FORM;pose proof (and_right _ _ _ H6) as H7.
 pose proof (and_left _ _ _ H7) as SX;pose proof (and_right _ _ _ H7) as H8.
 pose proof (and_left _ _ _ H8) as SB;pose proof (and_right _ _ _ H8) as H9.
 pose proof (and_left _ _ _ H9) as ST;pose proof (and_right _ _ _ H9) as H10.
 pose proof (and_left _ _ _ H10) as SF;pose proof (and_right _ _ _ H10) as H11.
 pose proof (and_left _ _ _ H11) as QS;pose proof (and_right _ _ _ H11) as H12.
 pose proof (and_left _ _ _ H12) as QH;pose proof (and_right _ _ _ H12) as H13.
 pose proof (and_left _ _ _ H13) as OB;pose proof (and_right _ _ _ H13) as H14.
 pose proof (and_left _ _ _ H14) as OW;pose proof (and_right _ _ _ H14) as QT.

 pose proof (original_model _ _ MP) as MR;pose proof (normal_model _ _ MP) as MN.
 assert (SC:derives G (S.raw P Scope [Succ n;B0])).
 { eapply (ArithmeticReadbackScopes.endpoint_scope _ ArithmeticReadbackScopeSyntax.NormalRead false);[apply reflexive|exact MR|exact MR|exact MN|exact SB|L.head_bound QS]. }
 assert (SA:derives G (S.raw P Scope [n;x])).
 { eapply (ArithmeticReadbackScopes.endpoint_scope _ ArithmeticReadbackScopeSyntax.NormalRead false);[apply reflexive|exact MR|exact MR|exact MN|exact SX|L.head_bound QS]. }
 pose proof (renaming _ _ Datatypes.S H) as PH;rewrite input_rename in PH.
 eapply ex_elim;[exact (ArithmeticRawSingleSubstitution.original_exists G (syntax_bound P) (syntax_table P) M n x B0 MR C SC SA BN BT BX)|].
 unfold shift_formula;rewrite typing_rename,binary_rename.
 eapply with_substitution;[relax PH|eapply and_right;apply here].
Qed.
End ArithmeticTypedSourceNeutralTyping.
Print Assumptions ArithmeticTypedSourceNeutralTyping.application.
