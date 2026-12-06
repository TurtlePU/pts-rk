(** A neutral source application needs one worker row on the sorted
    codomain. Its selected output is a bounded actual SubstituteForm and
    a normal classifier typed at the original codomain sort. *)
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
Module ArithmeticTypedSourceNeutralWorker.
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

Definition value N r n D C U g v:=And (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N))
 J.SubstituteForm [r;Zero;n;C;U;v]) (K.sorted N n D v g).
Definition result N B r n D C U g:=BEx B (value (rename_parameters Datatypes.S N) (shift_term r) (shift_term n)
 (shift_term D) (shift_term C) (shift_term U) (shift_term g) (Var 0)).
Lemma value_rename N r n D C U g v f:rename_formula f (value N r n D C U g v)=value (rename_parameters f N) (rename_term f r)
 (rename_term f n) (rename_term f D) (rename_term f C) (rename_term f U) (rename_term f g) (rename_term f v).
Proof. unfold value;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.fact_rename,K.sorted_rename;reflexivity. Qed.
Lemma value_subst N r n D C U g v f:subst_formula f (value N r n D C U g v)=value (subst_parameters f N) (subst_term f r)
 (subst_term f n) (subst_term f D) (subst_term f C) (subst_term f U) (subst_term f g) (subst_term f v).
Proof. unfold value,K.sorted,sort,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite fact_subst,typing_subst,normal_subst;reflexivity. Qed.
Lemma result_rename N B r n D C U g f:rename_formula f (result N B r n D C U g)=result (rename_parameters f N) (rename_term f B)
 (rename_term f r) (rename_term f n) (rename_term f D) (rename_term f C) (rename_term f U) (rename_term f g).
Proof. unfold result,BEx;cbn [rename_formula];rewrite value_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Definition at_value G P N B r k C n D E t U g v V (MN:derives G (conditions N))
 (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) J.Push [Zero;n;U;E]))
 (QH:derives G (Le (F.sub r n t U B) (worker_bound N))) (BV:derives G (Le v B))
 (H:derives G (R.point P N (worker_bound N) (worker_table N) r k C n D E t (sort g) v V)):
 derives G (result N B r n D t U g).
Proof.
 apply (ex_intro _ _ v);unfold inst,result,BEx;cbn [subst_formula subst_term replace_zero];rewrite value_subst,parameters_inst,!instantiate_shift_term.
 apply and_intro;[exact BV|apply and_intro].
 - eapply F.body_sub;[exact MN|exact HP|eapply and_left;exact H|eapply transitive;[apply F.sub_monotone;exact BV|exact QH]].
 - eapply K.from_point;[exact MN|eapply and_left;exact H|exact H].
Defined.
Definition from_result G P N B r k C n D E t U g (MN:derives G (conditions N))
 (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) J.Push [Zero;n;U;E]))
 (QH:derives G (Le (F.sub r n t U B) (worker_bound N)))
 (H:derives G (R.result P N B (worker_bound N) (worker_table N) r k C n D E t (sort g))):
 derives G (result N B r n D t U g).
Proof.
 pose proof (push 2 B G _ MN) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite ArithmeticHereditaryFacts.fact_rename in PP;cbn [map rename_term] in PP.
 pose proof (push 2 B G _ QH) as PQ;unfold raise,F.sub,J.query in PQ;cbn [rename_formula] in PQ;rewrite invoke_rename in PQ;cbn [map rename_term] in PQ.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold raise;rewrite result_rename.
 eapply at_value;[relax PM|relax PP|relax PQ|apply under;exact (ArithmeticClauseAssignments.variable_bound 2 B G 1 ltac:(lia))|].
 unfold sort;rewrite <-ArithmeticArgumentPruning.unary_rename;apply here.
Defined.
Theorem row G P N J0 B r k C n D E t U g L (MN:derives G (conditions N)) (IH:derives G (W.row P N J0 B r))
 (HP:derives G (ArithmeticHereditaryFacts.fact (worker_table N) (Succ (worker_bound N)) J.Push [Zero;n;U;E]))
 (QH:derives G (Le (F.sub r n t U B) (worker_bound N)))
 (BD:derives G (W.data J0 t (sort g) L)) (QR:derives G (W.room N B r n D E t (sort g)))
 (TY:derives G (typing P k C t (sort g))) (NT:derives G (normal P k t)) (WF:derives G (W.wf N n D))
 (ENV:derives G (ArithmeticJointEnvironment.environment P N N L r k C n D E)):
 derives G (result N B r n D t U g).
Proof. eapply from_result;[exact MN|exact HP|exact QH|]. eapply W.select;[exact IH|exact BD|exact QR|exact TY|exact NT|exact WF|exact ENV]. Qed.
End ArithmeticTypedSourceNeutralWorker.
Print Assumptions ArithmeticTypedSourceNeutralWorker.row.
