(** Initial and binder cases for the grade of the original classifier. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationClosure ArithmeticIdentityReplaceSetup ArithmeticTypedSourceGradeCertificate ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceApplicationDispatch ArithmeticTypedSourceWorkerSelection ArithmeticTypedSourceNeutralWorker ArithmeticTypedSourceBetaRule ArithmeticTypedSingleSetup ArithmeticTypedSourceSuppliedApplication ArithmeticTypedSourceWorkerTransfer ArithmeticTypedSourcePrefixAgreement ArithmeticFusedWorkerRow ArithmeticFusedWorkerStep ArithmeticFusedDataEnvironment ArithmeticTypedLiftSetup.
From PTSrk.SelfConsistency Require Import ArithmeticTypingLeafValues ArithmeticRigidReadback ArithmeticNaturalFunctionality ArithmeticTypedSourceImagePrefix ArithmeticTypedSourceRankedPrefix ArithmeticNumericFiniteModel ArithmeticSourceEqualityPackets ArithmeticTypedSourceProductGrade ArithmeticTypedSourceLambda.
Module ArithmeticTypedSourceGradeCases.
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







Local Abbreviation grade:=ArithmeticTypedSourceGradeCertificate.grade.
Local Abbreviation image:=ArithmeticTypedSourceImages.image.
Local Abbreviation packet:=ArithmeticTypedSourceImages.packet.
Local Abbreviation prefix:=ArithmeticTypedSourceRankedPrefix.prefix.
Local Abbreviation agree:=ArithmeticTypedSourcePrefixAgreement.agree.
Local Lemma sort_rename a f:rename_term f (sort a)=sort (rename_term f a). Proof. apply ArithmeticArgumentPruning.unary_rename. Qed.
Definition sort_image G P n D a g v U d i K (M:derives G (conditions P)) (N:derives G (nat_value P g v))
 (H:derives G (image P n D (sort a) (sort g) U d i)):derives G (grade P n D (sort a) K).
Proof.
 pose proof (ArithmeticTypedSourceImages.reading _ _ _ _ _ _ _ _ _ H) as R.
 pose proof (ArithmeticRigidReadback.leaf G false _ _ _ _ _ n a d U (normal_model G P M) R) as E.
 pose proof (ArithmeticSourceEqualityPackets.change_result _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ E) H) as S.
 pose proof (ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ M) (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ S)) as GT.
 assert (EQ:derives G (Eq (nc 0) g)) by (eapply ArithmeticTreeDeductions.unary_injective;exact GT).
 assert (V:derives G (Eq Zero v)) by (eapply ArithmeticNaturalFunctionality.natural_unique;[exact (original_model G P M)|eapply two_equal;[exact EQ|apply eq_reflexivity|exact (ArithmeticTypedSourceLeafPackets.zero_value G P M)]|exact N]).
 eapply ArithmeticTypedSourceGradeCertificate.pack;[eapply left_equality;[exact V|apply ArithmeticOrderDeductions.zero]|exact N|exact H].
Defined.
Theorem sorted_classifier G P n D t a K (M:derives G (conditions P)) (H:derives G (packet P n D t (sort a))):derives G (grade P n D (sort a) K).
Proof.
 pose proof (push 8 (ArithmeticTypedSourcePackets.bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename,sort_rename.
 eapply (sort_image _ _ _ _ _ (Var 1) (Var 0) (Var 6) (Var 3) (Var 2));[apply under;exact PM|eapply and_left;apply here|].
 unfold up,sort;rewrite <-ArithmeticArgumentPruning.unary_rename;do 2 eapply and_right;apply here.
Qed.
Definition selected G K P n D i A (M:derives G (conditions P))
 (H:derives G (ArithmeticTypedSourceRankedPrefix.selected K P n D i A)):derives G (grade P n D A K).
Proof.
 pose proof (push 5 (ArithmeticTypedSourcePackets.bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename.
 match goal with |-derives (?A0::?GG) _=>pose proof (here GG A0) as D0 end.
 pose proof (and_right _ _ _ (and_left _ _ _ D0)) as X;pose proof (and_left _ _ _ X) as NN.
 eapply ArithmeticTypedSourceGradeCertificate.pack;[|exact NN|eapply and_right;exact X].
 eapply transitive;[eapply ArithmeticNumericFiniteModel.natural_value_bound;[apply original_model;apply under;exact PM|eapply and_left;exact NN|eapply and_right;exact NN]|eapply and_right;exact D0].
Defined.
Theorem variable G K W R P n C D i A (M:derives G (conditions P)) (PR:derives G (prefix K W R P n C D))
 (L:derives G (fact R (Succ W) Lookup [C;i;A])):derives G (grade P n D A K).
Proof. eapply selected;[exact M|eapply ArithmeticTypedSourceRankedPrefix.select_at;[exact PR|exact L]]. Qed.
Definition written G P n D A a v K (M:derives G (conditions P)) (N:derives G (nat_value P a v))
 (B:derives G (Le a K)) (H:derives G (packet P n D A (sort a))):derives G (grade P n D A K).
Proof. eapply ArithmeticTypedSourceGradeCertificate.from_sorted;[exact M|exact N| |exact H].
 eapply transitive;[eapply ArithmeticNumericFiniteModel.natural_value_bound;[exact (original_model _ _ M)|eapply and_left;exact N|eapply and_right;exact N]|exact B].
Defined.
Definition align G P n D E t A K (M:derives G (conditions P)) (AG:derives G (agree P n D E)) (O:derives G (grade P n E A K))
 (PK:derives G (packet P n D t A)):derives G (grade P n D A K).
Proof.
 pose proof (push 8 (ArithmeticTypedSourcePackets.bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 8 (ArithmeticTypedSourcePackets.bound P) G _ AG) as PA;unfold raise in PA;rewrite ArithmeticTypedSourcePrefixAgreement.agree_rename in PA.
 pose proof (push 8 (ArithmeticTypedSourcePackets.bound P) G _ O) as PO;unfold raise in PO;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename in PO.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact PK];unfold raise;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename.
 eapply (ArithmeticTypedSourceGradeCertificate.pack _ _ _ _ _ _ (Var 1) (Var 0) (Var 6) (Var 3) (Var 2));[|eapply and_left;apply here|do 2 eapply and_right;apply here].
 eapply (ArithmeticTypedSourceGradeCertificate.bound_image _ _ _ _ _ _ _ (Var 1) (Var 0) (Var 6) (Var 3) (Var 2));[apply under;exact PM|apply under;exact PA|eapply and_left;apply here|do 2 eapply and_right;apply here|apply under;exact PO].
Defined.
Definition product_at G P n D A B U V da ia db ib a av b bv c cv K
 (M:derives G (conditions P)) (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (NC:derives G (nat_value P c cv)) (MX:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Maximum [Succ av;bv;cv]))
 (DA:derives G (Le (Succ av) K)) (DB:derives G (Le bv K))
 (HA:derives G (image P n D A (sort a) U da ia)) (HB:derives G (image P (Succ n) (ext D U) B (sort b) V db ib))
 (HQ:derives G (ArithmeticTypedSourceLeafPackets.fits (normal_bound P) (pi_heads n D A B U V da db ia ib c))):
 derives G (grade P n D (pi A B) K).
Proof.
 eapply ArithmeticTypedSourceGradeCertificate.pack;[|exact NC|eapply ArithmeticTypedSourceImageBinders.product_body;[exact M|exact NA|exact NB|exact NC|exact MX|exact HA|exact HB|exact HQ]].
 eapply ArithmeticMaximumFunctionality.least;[eapply ArithmeticMaximumFunctionality.maximum_view;[exact (original_model _ _ M)|exact MX]|exact DA|exact DB].
Defined.
Definition product G P n D A B U V da ia db ib a av b bv K
 (M:derives G (conditions P)) (NA:derives G (nat_value P a av)) (NB:derives G (nat_value P b bv))
 (DA:derives G (Le (Succ av) K)) (DB:derives G (Le bv K))
 (HA:derives G (image P n D A (sort a) U da ia)) (HB:derives G (image P (Succ n) (ext D U) B (sort b) V db ib))
 (QP:derives G (ArithmeticTypedSourceLeafPackets.fits (normal_bound P) (pi_heads n D A B U V da db ia ib (ArithmeticTypedSourceProductGrade.ceiling a b))))
 (QN:derives G (Le (ArithmeticNumericEnvelopes.head_limit (Succ av)) (syntax_bound P)))
 (QM:derives G (ArithmeticTypedSourceLeafPackets.fits (syntax_bound P) [invoke Maximum [Succ av;bv;Succ av];invoke Maximum [Succ av;bv;bv]])):
 derives G (grade P n D (pi A B) K).
Proof.
 pose proof (ArithmeticTypedSourceProductGrade.construct G _ _ a av b bv (original_model _ _ M) NA NB QN (and_left _ _ _ QM) (and_left _ _ _ (and_right _ _ _ QM))) as GR.
 pose proof (push 2 (syntax_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (syntax_bound P) G _ NA) as PNA;unfold raise,nat_value in PNA;rewrite fact_rename in PNA.
 pose proof (push 2 (syntax_bound P) G _ NB) as PNB;unfold raise,nat_value in PNB;rewrite fact_rename in PNB.
 pose proof (push 2 (syntax_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite ArithmeticTypedSourceImages.image_rename,sort_rename in PHA.
 pose proof (push 2 (syntax_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite ArithmeticTypedSourceImages.image_rename,sort_rename in PHB;unfold ext in PHB;rewrite binary_rename in PHB.
 pose proof (push 2 (syntax_bound P) G _ DA) as PDA;unfold raise in PDA;cbn [rename_formula] in PDA.
 pose proof (push 2 (syntax_bound P) G _ DB) as PDB;unfold raise in PDB;cbn [rename_formula] in PDB.
 pose proof (push 2 (syntax_bound P) G _ QP) as PQP;unfold raise in PQP;rewrite ArithmeticTypedSourceLambda.fits_rename,ArithmeticTypedSourceLambda.pi_heads_rename,ArithmeticTypedSourceProductGrade.ceiling_rename in PQP.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact GR];unfold raise;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename;unfold pi;rewrite binary_rename.
 eapply (product_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Var 1) (Var 0));[apply under;exact PM|apply under;exact PNA|apply under;exact PNB|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|apply under;exact PDA|apply under;exact PDB|apply under;exact PHA|apply under;exact PHB|].
 eapply ArithmeticTypedSourceLambda.lower_pi;[eapply and_left;apply here|apply under;exact PQP].
Defined.
End ArithmeticTypedSourceGradeCases.
Print Assumptions ArithmeticTypedSourceGradeCases.sorted_classifier.
Print Assumptions ArithmeticTypedSourceGradeCases.variable.
Print Assumptions ArithmeticTypedSourceGradeCases.product.
