(** Compose original source child packets with a finite worker row in each
    normalized-head case. Each budget observation supplies bounded data and
    result carriers for the chosen row. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedLiftSetup ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceApplicationChildren
 ArithmeticTypedSourceSuppliedApplication.
Module ArithmeticTypedSourceApplicationDispatch.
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




























Local Abbreviation fs:=(nat->term).
Definition out Q (p:fs) s:=ArithmeticSourceEqualityPackets.equality Q (p 0) (p 1) (binary TApp (p 2) (p 4)) (binary TApp (p 3) (p 5)) s.
Lemma out_rename Q p s f:rename_formula f (out Q p s)=out (rename_parameters f Q) (ArithmeticTypedSourceApplicationCases.act f p) (rename_term f s).
Proof. unfold out,ArithmeticTypedSourceApplicationCases.act;rewrite ArithmeticSourceEqualityPackets.equality_rename,!binary_rename;reflexivity. Qed.
Lemma common_rename H0 P Q W0 O u Cc s f:rename_formula f (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O u Cc s)=
 ArithmeticTypedSourceSuppliedApplication.common (ArithmeticTypedSingleSetup.rename_parameters f H0) (rename_parameters f P) (rename_parameters f Q)
 (rename_term f W0) (rename_term f O) (rename_term f u) (rename_term f Cc) (rename_term f s).
Proof. unfold ArithmeticTypedSourceSuppliedApplication.common;cbn [rename_formula];rewrite ArithmeticTypedSingleSetup.conditions_rename,ArithmeticTypedSourceWorkerTransfer.extension_rename,ArithmeticTypedSourceWorkerTransfer.T.includes_rename,conditions_rename,model_rename,fact_rename;reflexivity. Qed.
(** The supplied certificates contain only the selected row, explicit capacity inequalities
    and the conditions for transporting already constructed finite checker tables. *)
Definition need H0 P Q (p:fs) (q:option ArithmeticWorkerTransportNeutral.kind) (w:fs) J0 B0 M:=
 And (Le (w 15) (ArithmeticIdentityReplaceSetup.syntax_bound (ArithmeticTypedSingleSetup.identity H0)))
 (And (ArithmeticFusedWorkerRow.row (ArithmeticTypedSingleSetup.new_source H0) (ArithmeticTypedSingleSetup.target H0) J0 B0 (w 15))
 (And (ArithmeticFusedWorkerRow.data J0 (w 11) (sort (w 16)) (ArithmeticFusedDataEnvironment.limit (p 0) (p 1) (w 10) (w 2)))
 (And (ArithmeticFusedWorkerStep.reset_room (ArithmeticTypedSingleSetup.target H0) B0 (w 15) (p 0) (p 1) (w 11) (sort (w 16)) (w 2))
 (And (Le B0 M) (And (ArithmeticTypedSourceApplicationClosure.allowance P Q (p 3) (p 5))
 (match q with
 |Some h=>And (Le (ArithmeticFusedWorkerStep.sub (w 15) (p 0) (w 11) (w 2) B0) (worker_bound (ArithmeticTypedSingleSetup.target H0)))
 (ArithmeticTypedSourceSuppliedApplication.neutral_room h P Q (p 0) (p 1) (p 2) (p 4) (p 7) (w 0) (w 1) (w 2) (w 11) (w 15) M)
 |None=>And (ArithmeticFusedWorkerRow.data J0 (w 1) (w 11) (ArithmeticFusedDataEnvironment.limit (p 0) (p 1) (w 10) (w 2)))
 (And (ArithmeticFusedWorkerStep.reset_room (ArithmeticTypedSingleSetup.target H0) B0 (w 15) (p 0) (p 1) (w 1) (w 11) (w 2))
 (And (ArithmeticFusedWorkerStep.guards (ArithmeticTypedSingleSetup.target H0) B0 (w 15) (p 0) (w 0) (w 1) (w 11) (w 2))
 (ArithmeticTypedSourceSuppliedApplication.lambda_room P Q (p 0) (p 2) (p 4) (p 7) (w 2) M)))
 end)))))).
Definition fund H0 P Q p q w lim:=ArithmeticBoundedQuantifierBlocks.exists_block 3 lim
 (need (ArithmeticTypedSingleSetup.up_parameters 3 H0) (up_parameters 3 P) (up_parameters 3 Q) (ArithmeticTypedSourceApplicationCases.lifts0 3 p) q (ArithmeticTypedSourceApplicationCases.lifts0 3 w) (Var 2) (Var 1) (Var 0)).
Definition support H0 P Q p q lim:=ArithmeticBoundedQuantifierBlocks.alls 18 (bound (ArithmeticTypedSingleSetup.source H0))
 (Imp (ArithmeticTypedSourceApplicationCases.data (up_parameters 18 (ArithmeticTypedSingleSetup.source H0)) (ArithmeticTypedSourceApplicationCases.lifts0 18 p) q Var)
 (fund (ArithmeticTypedSingleSetup.up_parameters 18 H0) (up_parameters 18 P) (up_parameters 18 Q) (ArithmeticTypedSourceApplicationCases.lifts0 18 p) q Var (up 18 lim))).
Definition solve G H0 P Q p q w W0 O s J0 B0 M
 (COMMON:derives G (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O (p 4) (p 7) s))
 (HX:derives G (ArithmeticTypedSourceApplicationCases.data (ArithmeticTypedSingleSetup.source H0) p q w))
 (HN:derives G (need H0 P Q p q w J0 B0 M)):derives G (out Q p s).
Proof.
 pose proof (and_left _ _ _ HX) as CH;pose proof (and_left _ _ _ (and_right _ _ _ HX)) as RF;pose proof (and_right _ _ _ (and_right _ _ _ HX)) as RU.
 pose proof (and_left _ _ _ HN) as BW;apply and_right in HN;pose proof (and_left _ _ _ HN) as ROW;apply and_right in HN.
 pose proof (and_left _ _ _ HN) as DC;apply and_right in HN;pose proof (and_left _ _ _ HN) as RC;apply and_right in HN.
 pose proof (and_left _ _ _ HN) as BM;apply and_right in HN;pose proof (and_left _ _ _ HN) as CR;apply and_right in HN.
 destruct q as [h|].
 - eapply ArithmeticTypedSourceSuppliedApplication.neutral;[exact COMMON|exact CH|exact RF|exact RU|exact BW|exact ROW|eapply and_left;exact HN|
   exact DC|exact RC|exact BM|eapply and_right;exact HN|exact CR].
 - eapply ArithmeticTypedSourceSuppliedApplication.lambda;[exact COMMON|exact CH|exact RF|exact RU|exact BW|exact ROW|eapply and_left;exact HN|
   eapply and_left;eapply and_right;exact HN|eapply and_left;do 2 eapply and_right;exact HN|
   exact DC|exact RC|exact BM|do 3 eapply and_right;exact HN|exact CR].
Defined.
Definition funded G H0 P Q (p:fs) q w W0 O s lim
 (COMMON:derives G (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O (p 4) (p 7) s)) (HX:derives G (ArithmeticTypedSourceApplicationCases.data (ArithmeticTypedSingleSetup.source H0) p q w))
 (HF:derives G (fund H0 P Q p q w lim)):derives G (out Q p s).
Proof.
 pose proof (push 3 lim G _ COMMON) as PC;unfold raise in PC;rewrite common_rename in PC.
 pose proof (push 3 lim G _ HX) as PX;unfold raise in PX;rewrite ArithmeticTypedSourceApplicationCases.data_rename in PX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HF];unfold raise;rewrite out_rename.
 eapply (solve _ (ArithmeticTypedSingleSetup.up_parameters 3 H0) (up_parameters 3 P) _ _ q (ArithmeticTypedSourceApplicationCases.lifts0 3 w) (up 3 W0) (up 3 O) _ (Var 2) (Var 1) (Var 0));
 [apply under;exact PC|apply under;exact PX|apply here].
Defined.
Definition selected G H0 P Q (p:fs) q W0 O s lim
 (COMMON:derives G (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O (p 4) (p 7) s)) (HN:derives G (ArithmeticTypedSourceApplicationCases.variant (ArithmeticTypedSingleSetup.source H0) p q))
 (FUND:derives G (support H0 P Q p q lim)):derives G (out Q p s).
Proof.
 pose proof (push 18 (bound (ArithmeticTypedSingleSetup.source H0)) G _ COMMON) as PC;unfold raise in PC;rewrite common_rename in PC.
 pose proof (ArithmeticBoundedQuantifierBlocks.fresh 18 (bound (ArithmeticTypedSingleSetup.source H0)) G _ FUND) as F0.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HN];unfold raise;rewrite out_rename.
 eapply (funded _ (ArithmeticTypedSingleSetup.up_parameters 18 H0) (up_parameters 18 P) _ _ q Var (up 18 W0) (up 18 O) _ (up 18 lim)).
 - apply under;exact PC.
 - apply here.
 - eapply imp_elim;[apply under;exact F0|apply here].
Defined.
Definition dispatch G H0 P Q (p:fs) W0 O s lim
 (COMMON:derives G (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O (p 4) (p 7) s)) (ALL:derives G (ArithmeticTypedSourceApplicationCases.alternatives (ArithmeticTypedSingleSetup.source H0) p))
 (FUND:forall q,derives G (support H0 P Q p q lim)):derives G (out Q p s).
Proof.
 eapply or_elim;[exact ALL|eapply (selected _ _ _ _ _ None);[apply under;exact COMMON|apply here|apply under;apply FUND]|].
 eapply or_elim;[apply here|eapply (selected _ _ _ _ _ (Some ArithmeticWorkerTransportNeutral.SortHead));[do 2 apply under;exact COMMON|apply here|do 2 apply under;apply FUND]|].
 eapply or_elim;[apply here|eapply (selected _ _ _ _ _ (Some ArithmeticWorkerTransportNeutral.VariableHead));[do 3 apply under;exact COMMON|apply here|do 3 apply under;apply FUND]|].
 eapply or_elim;[apply here|eapply (selected _ _ _ _ _ (Some ArithmeticWorkerTransportNeutral.ProductHead));[do 4 apply under;exact COMMON|apply here|do 4 apply under;apply FUND]|
 eapply (selected _ _ _ _ _ (Some ArithmeticWorkerTransportNeutral.ApplicationHead));[do 4 apply under;exact COMMON|apply here|do 4 apply under;apply FUND]].
Defined.
Theorem congruence G H0 P Q (p:fs) W0 O s lim
 (COMMON:derives G (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O (p 4) (p 7) s))
 (HF:derives G (ArithmeticSourceEqualityPackets.equality (ArithmeticTypedSingleSetup.source H0) (p 0) (p 1) (p 2) (p 3) (pi (p 6) (p 7))))
 (HU:derives G (ArithmeticSourceEqualityPackets.equality (ArithmeticTypedSingleSetup.source H0) (p 0) (p 1) (p 4) (p 5) (p 6)))
 (FUND:forall q,derives G (support H0 P Q p q lim)):derives G (out Q p s).
Proof.
 pose proof (ArithmeticTypedLiftSetup.source_model G (ArithmeticTypedSingleSetup.lift_setup H0) (ArithmeticTypedSingleSetup.models G H0 (and_left _ _ _ COMMON))) as MS.
 eapply dispatch;[exact COMMON|eapply ArithmeticTypedSourceApplicationCases.split;[exact MS|eapply ArithmeticTypedSourceApplicationChildren.equality;[exact MS|exact HF|exact HU]]|exact FUND].
Qed.
Definition reflexive_input (p:fs) i:=match i with 3=>p 2|5=>p 4|_=>p i end.
Theorem typing G H0 P Q (p:fs) W0 O s lim (COMMON:derives G (ArithmeticTypedSourceSuppliedApplication.common H0 P Q W0 O (p 4) (p 7) s))
 (HF:derives G (ArithmeticTypedSourceImages.packet (ArithmeticTypedSingleSetup.source H0) (p 0) (p 1) (p 2) (pi (p 6) (p 7))))
 (HU:derives G (ArithmeticTypedSourceImages.packet (ArithmeticTypedSingleSetup.source H0) (p 0) (p 1) (p 4) (p 6)))
 (FUND:forall q,derives G (support H0 P Q (reflexive_input p) q lim)):
 derives G (ArithmeticTypedSourceImages.packet Q (p 0) (p 1) (binary TApp (p 2) (p 4)) s).
Proof.
 pose proof (congruence G H0 P Q (reflexive_input p) W0 O s lim COMMON (ArithmeticSourceEqualityPackets.reflexive _ _ _ _ _ _ HF) (ArithmeticSourceEqualityPackets.reflexive _ _ _ _ _ _ HU) FUND) as X0.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact X0];unfold raise;rewrite ArithmeticTypedSourceImages.packet_rename,binary_rename.
 eapply ArithmeticTypedSourceImages.pack;unfold ArithmeticSourceEqualityPackets.left_point;eapply and_left;apply here.
Qed.
End ArithmeticTypedSourceApplicationDispatch.
Print Assumptions ArithmeticTypedSourceApplicationDispatch.typing.
Print Assumptions ArithmeticTypedSourceApplicationDispatch.congruence.
