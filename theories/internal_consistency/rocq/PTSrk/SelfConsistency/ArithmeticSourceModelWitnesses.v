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
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticWorkerBodyRows ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax ArithmeticNumeralDeductions ArithmeticProductComparison.
From PTSrk.SelfConsistency Require Import ArithmeticTypedModels ArithmeticSourceWindowBudget.
Module ArithmeticSourceModelWitnesses.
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
Module Rows:=ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax.
Module Fixed:=ArithmeticTowerFixedIteration.ArithmeticTowerFixedIteration.
Module Bounds:=ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module Transfer:=ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer.

(** A proof in the old context remains available after opening existential witnesses. *)
Definition extends (G J:list formula) (f:nat->nat):=forall F,derives G F->derives J (rename_formula f F).
Definition under_binder G F:extends G (F::map shift_formula G) S.
Proof. intros B H;apply under;exact (renaming _ _ S H). Defined.
Definition under_block k G V F:extends G (F::context k V G) (fun i=>k+i).
Proof. intros B H;apply under;apply push;exact H. Defined.
Definition limit M:=Bounds.iterate 256 M.
Lemma limit_rename M f:rename_term f (limit M)=limit (rename_term f M).
Proof. apply Bounds.iterate_rename. Qed.
Definition cap G M:derives G (Le M (limit M)).
Proof. apply Bounds.increasing. Defined.
Definition storage G s M (S0:derives G (Le s M)):derives G (Le (Models.storage s) (limit M)).
Proof.
 pose proof (Bounds.expression_bound (Models.storage (Var 0)) G (fun _=>s) M (fun _=>S0)) as B.
 rewrite Models.storage_subst in B;eapply transitive;[exact B|apply Bounds.height_monotone;vm_compute;lia].
Defined.
Definition carriers G s B (L:derives G (Le s B)):derives G (And (Le (Models.syntax_limit s) (Bounds.iterate 256 B)) (Le (Models.normal_limit s) (Bounds.iterate 256 B))).
Proof.
 apply and_intro.
 - pose proof (Bounds.expression_bound (Models.syntax_limit (Var 0)) G (fun _=>s) B (fun _=>L)) as E;rewrite Models.syntax_limit_subst in E.
   eapply transitive;[exact E|apply Bounds.height_monotone;vm_compute;lia].
 - pose proof (Bounds.expression_bound (Models.normal_limit (Var 0)) G (fun _=>s) B (fun _=>L)) as E;rewrite Models.normal_limit_subst in E.
   eapply transitive;[exact E|apply Bounds.height_monotone;vm_compute;lia].
Defined.
Definition with_model G s B (C:forall J f R N T A,extends G J f->
 derives J (Le R (Models.storage (rename_term f s)))->derives J (Le N (Models.storage (rename_term f s)))->
 derives J (Le T (Models.storage (rename_term f s)))->derives J (Le A (Models.storage (rename_term f s)))->
 derives J (conditions (Models.instance (rename_term f s) R N T A))->derives J (rename_formula f B)):derives G B.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticTypedModels.construct G s)].
 unfold raise;eapply (C _ (fun i=>4+i) (Var 3) (Var 2) (Var 1) (Var 0)).
 - apply under_block.
 - apply under;rewrite <-Models.storage_rename;apply ArithmeticClauseAssignments.variable_bound;lia.
 - apply under;rewrite <-Models.storage_rename;apply ArithmeticClauseAssignments.variable_bound;lia.
 - apply under;rewrite <-Models.storage_rename;apply ArithmeticClauseAssignments.variable_bound;lia.
 - apply under;rewrite <-Models.storage_rename;apply ArithmeticClauseAssignments.variable_bound;lia.
 - apply Models.ready,here.
Defined.
Definition with_digit G h M b T i B (H:derives G (ArithmeticTowerSyntax.segment h M b T)) (L:derives G (Le i h))
 (C:forall J f x,extends G J f->derives J (Le x (rename_term f M))->
 derives J (ArithmeticBoundedDigits.digitF (rename_term f T) (rename_term f b) (rename_term f i) x)->
 derives J (rename_formula f B)):derives G B.
Proof.
 eapply ex_elim;[exact (Rows.node_digits _ _ _ _ _ (Rows.segment_node _ _ _ _ _ _ H L))|].
 apply (C _ S (Var 0));[apply under_binder|eapply and_left;apply here|eapply and_right;apply here].
Defined.
End ArithmeticSourceModelWitnesses.
Print Assumptions ArithmeticSourceModelWitnesses.storage.
Print Assumptions ArithmeticSourceModelWitnesses.with_model.
Print Assumptions ArithmeticSourceModelWitnesses.with_digit.
