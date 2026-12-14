(** Assemble both readback images into the source normalization conclusion.
    Self-readback scripts for the two actual normal outputs are constructed
    inside the destination table using only their numerical allowance. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationReadback ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticQuoteOutputSyntax.
Module ArithmeticTypedSourceNormalizationClosure.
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
Module I:=ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Module W:=ArithmeticReadbackWitness.ArithmeticReadbackWitness.
Definition observed P n D t T u:=ArithmeticBoundedQuantifierBlocks.exists_block 2 (bound P)
 (I.image (up_parameters 2 P) (up 2 n) (up 2 D) (up 2 t) (up 2 T) (up 2 u) (Var 1) (Var 0)).
Lemma observed_rename P n D t T u f : rename_formula f (observed P n D t T u)=
 observed (rename_parameters f P) (rename_term f n) (rename_term f D) (rename_term f t) (rename_term f T) (rename_term f u).
Proof. unfold observed;rewrite block_rename,I.image_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Definition scripts G P n D t T u d j (R:derives G (read P n t d u)) (Y:derives G (typing P n D u T))
 (N:derives G (normal P n u)) (S:derives G (read P n u j u)):derives G (observed P n D t T u).
Proof. eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>j|_=>d end)).
 - intros [|[|i]] Hi;try lia;[exact (read_bound _ _ _ _ _ _ 2 S)|exact (read_bound _ _ _ _ _ _ 2 R)].
 - rewrite I.image_subst,parameters_assign,!assign_up;apply and_intro;[exact R|apply and_intro;[exact Y|apply and_intro;assumption]].
Defined.
Definition with_read G P n D t T u d (R:derives G (read P n t d u)) (Y:derives G (typing P n D u T))
 (N:derives G (normal P n u)) (S:derives G (A.readable P n u u)):derives G (observed P n D t T u).
Proof.
 pose proof (renaming _ _ Datatypes.S R) as PR;rewrite read_rename in PR.
 pose proof (renaming _ _ Datatypes.S Y) as PY;rewrite typing_rename in PY.
 pose proof (renaming _ _ Datatypes.S N) as PN;rewrite normal_rename in PN.
 eapply ex_elim;[exact S|];unfold shift_formula;rewrite observed_rename.
 eapply scripts;[relax PR|relax PY|relax PN|eapply and_right;apply here].
Defined.
Definition with_self G P n D t T u (R:derives G (A.readable P n t u)) (Y:derives G (typing P n D u T))
 (N:derives G (normal P n u)) (S:derives G (A.readable P n u u)):derives G (observed P n D t T u).
Proof.
 pose proof (renaming _ _ Datatypes.S Y) as PY;rewrite typing_rename in PY.
 pose proof (renaming _ _ Datatypes.S N) as PN;rewrite normal_rename in PN.
 pose proof (renaming _ _ Datatypes.S S) as PS;rewrite A.readable_rename in PS.
 eapply ex_elim;[exact R|];unfold shift_formula;rewrite observed_rename.
 eapply with_read;[eapply and_right;apply here|relax PY|relax PN|relax PS].
Defined.
Definition quote G P B n u (M:derives G (conditions P))
 (BS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity B) (syntax_bound P)))
 (BQ:derives G (Le (ArithmeticFusedDomainQuotation.capacity B) (normal_bound P)))
 (BN:derives G (Le n B)) (BU:derives G (Le u B)) (N:derives G (normal P n u)):derives G (A.readable P n u u).
Proof. eapply ex_elim;[exact (ArithmeticFusedDomainQuotation.quote G P B n u M BS BQ BN BU N)|].
 unfold shift_formula;rewrite A.readable_rename;eapply (W.introduce _ _ _ _ _ _ (Var 0));do 2 eapply and_right;apply here.
Defined.
Definition at_subject G P n D t A u T g v d j (N:derives G (nat_value P g v))
 (IM:derives G (I.image P n D t T u d j)) (C:derives G (observed P n D A (sort g) T)):derives G (I.packet P n D t A).
Proof.
 pose proof (push 2 (bound P) G _ N) as PN;unfold raise,nat_value in PN;rewrite fact_rename in PN;cbn [map] in PN.
 pose proof (push 2 (bound P) G _ IM) as PX;unfold raise in PX;rewrite I.image_rename in PX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact C];unfold raise;rewrite I.packet_rename.
 eapply I.pack;apply and_intro;[relax PN|apply and_intro;[relax PX|]]. unfold sort;rewrite <-ArithmeticArgumentPruning.unary_rename;apply here.
Defined.
Definition combine G P n D t A u T g v (N:derives G (nat_value P g v))
 (IM:derives G (observed P n D t T u)) (C:derives G (observed P n D A (sort g) T)):derives G (I.packet P n D t A).
Proof.
 pose proof (push 2 (bound P) G _ N) as PN;unfold raise,nat_value in PN;rewrite fact_rename in PN;cbn [map] in PN.
 pose proof (push 2 (bound P) G _ C) as PC;unfold raise,sort in PC;rewrite observed_rename,ArithmeticArgumentPruning.unary_rename in PC.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact IM];unfold raise;rewrite I.packet_rename.
 eapply at_subject;[relax PN|apply here|relax PC].
Defined.
Theorem close G P B n D t A u T g v (M:derives G (conditions P))
 (BS:derives G (Le (ArithmeticPolynomialWorkerScope.capacity B) (syntax_bound P)))
 (BQ:derives G (Le (ArithmeticFusedDomainQuotation.capacity B) (normal_bound P)))
 (BN:derives G (Le n B)) (BU:derives G (Le u B)) (BT:derives G (Le T B))
 (NV:derives G (nat_value P g v)) (RU:derives G (A.readable P n t u)) (RT:derives G (A.readable P n A T))
 (TU:derives G (typing P n D u T)) (NU:derives G (normal P n u))
 (TT:derives G (typing P n D T (sort g))) (NT:derives G (normal P n T)):
 derives G (I.packet P n D t A).
Proof.
 eapply combine;[exact NV|eapply with_self;[exact RU|exact TU|exact NU|]|eapply with_self;[exact RT|exact TT|exact NT|]];
 eapply quote;[exact M|exact BS|exact BQ|exact BN|exact BU|exact NU|exact M|exact BS|exact BQ|exact BN|exact BT|exact NT].
Qed.
End ArithmeticTypedSourceNormalizationClosure.
Print Assumptions ArithmeticTypedSourceNormalizationClosure.close.
