(** Export readback of a raw application into the actual destination proof table.
    The application succeeds on the two normalized operands. All helper tables
    and both the mass witness and the final script are constructed inside EA. *)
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
Module ArithmeticTypedSourceApplicationReadback.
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

Module E:=ArithmeticJointReadbackExport.ArithmeticJointReadbackExport.
Module J:=ArithmeticJointReadbackInitialSetup.ArithmeticJointReadbackInitialSetup.
Module K:=ArithmeticJointReadbackOutputPackage.ArithmeticJointReadbackOutputPackage.
Module T:=ArithmeticTypedSourceTransfer.ArithmeticTypedSourceTransfer.
Module W:=ArithmeticReadbackWitness.ArithmeticReadbackWitness.
Module A:=ArithmeticJointReadbackUniformApplication.ArithmeticJointReadbackUniformApplication.
Definition readable P n t v:=W.witness (normal_bound P) (normal_table P) n t v.
Lemma readable_rename P n t v f : rename_formula f (readable P n t v)=
 readable (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f v).
Proof. apply W.witness_rename. Qed.
Definition covering P B V:=And (T.models P) (And (Le B (syntax_bound P)) (Le V (normal_bound P))).
Lemma covering_rename P B V f : rename_formula f (covering P B V)=
 covering (rename_parameters f P) (rename_term f B) (rename_term f V).
Proof. unfold covering;cbn [rename_formula];rewrite T.models_rename;reflexivity. Qed.
Definition transport G P B V R N n t v (C:derives G (covering P B V))
 (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
 (EX:derives G (W.witness V N n t v)):derives G (readable P n t v).
Proof.
 pose proof (renaming _ _ Datatypes.S C) as PC;rewrite covering_rename in PC.
 pose proof (renaming _ _ Datatypes.S MR) as PM;rewrite model_rename in PM;cbn [rename_term] in PM.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN;cbn [rename_term] in PN.
 eapply ex_elim;[exact EX|]. unfold shift_formula;rewrite readable_rename.
 apply (W.introduce _ _ _ _ _ _ (Var 0)).
 eapply ArithmeticRelativeModelCarrier.two_model_fact;
 [do 2 eapply and_right;relax PC|eapply and_left;eapply and_right;relax PC|
 relax PM|do 2 eapply and_left;relax PC|relax PN|eapply and_right;eapply and_left;relax PC|eapply and_right;apply here].
Defined.
Definition application_point G P B V M Q n t v R H N S J0 Z O X L
 (C:derives G (covering P (E.original B V M Q) (E.normal B V M Q)))
 (K0:derives G (K.point B V M Q n t v R H N S J0 Z O X L)):derives G (readable P n t v).
Proof.
 pose proof (J.ready G B V M Q R H N S J0 Z O X L (and_left _ _ _ K0)) as MM.
 pose (F:=J.parameters B V M Q H R N S J0 Z O X L).
 eapply (transport G P (E.original B V M Q) (E.normal B V M Q) R N);[exact C| | |].
 - exact (ArithmeticJointReadbackResources.original_model G F MM).
 - exact (ArithmeticJointReadbackSetup.normal_model G F MM).
 - exact (W.joint G F n t v _ (and_right _ _ _ K0)).
Defined.
Definition from_package G P B V M Q n t v (C:derives G (covering P (E.original B V M Q) (E.normal B V M Q)))
 (EX:derives G (K.package B V M Q n t v)):derives G (readable P n t v).
Proof.
 pose proof (push 9 (K.storage B V M Q) G _ C) as PC;unfold raise in PC;rewrite covering_rename,E.original_rename,E.normal_rename in PC.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX];unfold raise;rewrite readable_rename.
 eapply application_point;[relax PC|apply here].
Defined.
Definition application G P Q r n f c F u d X v (M:derives G (conditions P))
 (C:derives G (covering Q (E.original (syntax_bound P) (normal_bound P) (worker_bound P) (A.seed (normal_bound P) f u))
 (E.normal (syntax_bound P) (normal_bound P) (worker_bound P) (A.seed (normal_bound P) f u))))
 (RF:derives G (read P n f c F)) (RU:derives G (read P n u d X))
 (AP:derives G (ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) ArithmeticHereditaryProgram.Apply [r;n;F;X;v])):
 derives G (readable Q n (binary TApp f u) v).
Proof.
 eapply from_package;[exact C|]. eapply (A.construct G (syntax_bound P) (normal_bound P) (worker_bound P) (syntax_table P) (normal_table P) (worker_table P) r n f c F u d X v). apply and_intro;[exact (original_model _ _ M)|apply and_intro;[exact (normal_model _ _ M)|]].
 apply and_intro;[exact (worker_model _ _ M)|apply and_intro;[exact RF|apply and_intro;[exact RU|exact AP]]].
Qed.
End ArithmeticTypedSourceApplicationReadback.
Print Assumptions ArithmeticTypedSourceApplicationReadback.application.
