(** Select the typed worker row on a normal body and its sorted codomain
    in one and the same singleton. The output retains both genuine
    SubstituteForm facts, the Apply fact, and both normalized typings. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedReplacementSyntax ArithmeticFusedWorkerRow ArithmeticFusedWorkerStep
 ArithmeticJointEnvironment ArithmeticTypedSourceSortedWorker ArithmeticHereditaryFunctionSetup ArithmeticFusedIdentityLimit.
Module ArithmeticTypedSourcePairedWorker.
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








Module R:=ArithmeticTypedReplacementSyntax.ArithmeticTypedReplacementSyntax.
Module W:=ArithmeticFusedWorkerRow.ArithmeticFusedWorkerRow.
Module F:=ArithmeticFusedWorkerStep.ArithmeticFusedWorkerStep.
Module K:=ArithmeticTypedSourceSortedWorker.ArithmeticTypedSourceSortedWorker.
Module J:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition value N q n D A t C U g v T:=And (F.value N q n D A t C U v T) (K.sorted N n D T g).
Definition result N B q n D A t C U g:=ArithmeticBoundedQuantifierBlocks.exists_block 2 B
 (value (up_parameters 2 N) (up 2 q) (up 2 n) (up 2 D) (up 2 A) (up 2 t) (up 2 C) (up 2 U) (up 2 g) (Var 1) (Var 0)).
Lemma value_rename N q n D A t C U g v T f:rename_formula f (value N q n D A t C U g v T)=
 value (rename_parameters f N) (rename_term f q) (rename_term f n) (rename_term f D) (rename_term f A)
 (rename_term f t) (rename_term f C) (rename_term f U) (rename_term f g) (rename_term f v) (rename_term f T).
Proof. unfold value;cbn [rename_formula];rewrite F.value_rename,K.sorted_rename;reflexivity. Qed.
Lemma value_subst N q n D A t C U g v T f:subst_formula f (value N q n D A t C U g v T)=
 value (subst_parameters f N) (subst_term f q) (subst_term f n) (subst_term f D) (subst_term f A)
 (subst_term f t) (subst_term f C) (subst_term f U) (subst_term f g) (subst_term f v) (subst_term f T).
Proof. unfold value,K.sorted,sort;cbn [subst_formula];rewrite F.value_subst,typing_subst,normal_subst;reflexivity. Qed.
Lemma result_rename N B q n D A t C U g f:rename_formula f (result N B q n D A t C U g)=result
 (rename_parameters f N) (rename_term f B) (rename_term f q) (rename_term f n) (rename_term f D) (rename_term f A)
 (rename_term f t) (rename_term f C) (rename_term f U) (rename_term f g).
Proof. unfold result;rewrite block_rename,value_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Definition assemble G P N B q n D Ann t C U A E g v T (MN:derives G (conditions N))
 (heads:derives G (F.guards N B q n Ann t C U)) (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) J.Push [Zero;n;U;E]))
 (BV:derives G (Le v B)) (BT:derives G (Le T B))
 (SUB:derives G (R.point P N (worker_bound N) (worker_table N) q (Succ n) (ext D A) n D E t C v T))
 (CLASS:derives G (R.result P N B (worker_bound N) (worker_table N) q (Succ n) (ext D A) n D E C (sort g))):
 derives G (result N B q n D Ann t C U g).
Proof.
 pose proof (and_left _ _ _ SUB) as RT;pose proof (and_left _ _ _ (and_right _ _ _ SUB)) as RC.
 pose proof (F.body_sub G N q n E t U v MN HP RT (transitive _ _ _ _ (F.sub_monotone _ _ _ _ _ _ _ BV) (and_left _ _ _ heads))) as SF.
 pose proof (F.body_sub G N q n E C U T MN HP RC (transitive _ _ _ _ (F.sub_monotone _ _ _ _ _ _ _ BT) (and_left _ _ _ (and_right _ _ _ heads)))) as SC.
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>T|_=>v end)).
 - intros [|[|i]] H;try lia;assumption.
 - rewrite value_subst,parameters_assign,!assign_up;apply and_intro;[|eapply K.companion;[exact MN|exact RC|exact CLASS]].
   apply and_intro;[exact SF|apply and_intro;[exact SC|apply and_intro]].
   + eapply ArithmeticHereditaryConstructors.apply_beta;[exact (worker_model _ _ MN)|exact SF|].
     eapply transitive;[exact (F.app_monotone _ _ _ _ _ _ _ _ BV)|do 2 eapply and_right;exact heads].
   + apply and_intro;[eapply and_left;do 2 eapply and_right;exact SUB|eapply and_left;do 3 eapply and_right;exact SUB].
Defined.
Definition from_pair G P N B q n D Ann t C U A E g (MN:derives G (conditions N))
 (heads:derives G (F.guards N B q n Ann t C U)) (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) J.Push [Zero;n;U;E]))
 (BODY:derives G (R.result P N B (worker_bound N) (worker_table N) q (Succ n) (ext D A) n D E t C))
 (CLASS:derives G (R.result P N B (worker_bound N) (worker_table N) q (Succ n) (ext D A) n D E C (sort g))):
 derives G (result N B q n D Ann t C U g).
Proof.
 pose proof (push 2 B G _ MN) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 B G _ heads) as PH;unfold raise in PH;rewrite F.guards_rename in PH.
 pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite ArithmeticHereditaryFacts.fact_rename in PP;cbn [map rename_term] in PP.
 pose proof (push 2 B G _ CLASS) as PC;unfold raise,ext,sort in PC;rewrite R.result_rename,binary_rename,ArithmeticArgumentPruning.unary_rename in PC;cbn [rename_term] in PC.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact BODY];unfold raise;rewrite result_rename.
 eapply assemble;[relax PM|relax PH|relax PP|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 B G 1 ltac:(lia))|
 apply under;exact (ArithmeticClauseAssignments.variable_bound 2 B G 0 ltac:(lia))| |relax PC].
 unfold ext;rewrite <-binary_rename;apply here.
Defined.
Theorem row G P N J0 B q n D Ann t C U A E g L (MN:derives G (conditions N))
 (IH:derives G (W.row P N J0 B q)) (heads:derives G (F.guards N B q n Ann t C U))
 (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) J.Push [Zero;n;U;E]))
 (H1:derives G (W.data J0 t C L)) (H2:derives G (W.data J0 C (sort g) L))
 (Q1:derives G (W.room N B q n D E t C)) (Q2:derives G (W.room N B q n D E C (sort g)))
 (TY:derives G (typing P (Succ n) (ext D A) t C)) (NT:derives G (normal P (Succ n) t))
 (CT:derives G (typing P (Succ n) (ext D A) C (sort g))) (NC:derives G (normal P (Succ n) C))
 (WF:derives G (W.wf N n D)) (ENV:derives G (ArithmeticJointEnvironment.environment P N N L q (Succ n) (ext D A) n D E)):
 derives G (result N B q n D Ann t C U g).
Proof.
 eapply from_pair;[exact MN|exact heads|exact HP| |];eapply W.select;
 [exact IH|exact H1|exact Q1|exact TY|exact NT|exact WF|exact ENV|exact IH|exact H2|exact Q2|exact CT|exact NC|exact WF|exact ENV].
Qed.
End ArithmeticTypedSourcePairedWorker.
Print Assumptions ArithmeticTypedSourcePairedWorker.row.
