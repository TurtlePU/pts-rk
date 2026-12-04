(** Identify the raw output in hereditary substitution readback with the
    original single substitution appearing in a source typing rule. *)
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
Module ArithmeticTypedSourceClassifierReadback.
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
Module E:=ArithmeticJointReadbackExport.ArithmeticJointReadbackExport.
Module F:=ArithmeticElementaryReadbackNaturality.ArithmeticElementaryReadbackNaturality.
Module R:=ArithmeticRawReadbackPackage.ArithmeticRawReadbackPackage.
Module W:=ArithmeticReadbackWitness.ArithmeticReadbackWitness.
Definition source B O M H n I u t s:=And (model B O (Succ B))
 (And (ArithmeticHereditaryFacts.model M O (Succ B) H (Succ M))
 (And (ArithmeticHereditaryFacts.fact H (Succ M) ArithmeticHereditaryProgram.Identity [n;I])
 (And (fact O (Succ B) Scope [Succ n;t]) (fact O (Succ B) Substitute [Zero;u;t;s])))).
Lemma source_rename B O M H n I u t s f:rename_formula f (source B O M H n I u t s)=
 source (rename_term f B) (rename_term f O) (rename_term f M) (rename_term f H) (rename_term f n)
 (rename_term f I) (rename_term f u) (rename_term f t) (rename_term f s).
Proof. unfold source;cbn [rename_formula];rewrite model_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticHereditaryFacts.fact_rename,!fact_rename;reflexivity. Qed.
Definition identify G B V Y Z n I u t s v O N J x c H
 (S:derives G (source B O Y H n I u t s))
 (P:derives G (R.point B V Y Z n (ext I u) t v O N J x c)):
 derives G (W.witness V N n s v).
Proof.
 pose (fields:=fun k=>nth k [B;O;Y;J;H;n;I;u;t;s;x] Zero).
 assert (EQ:derives G (Eq x s)).
 { eapply (ArithmeticRawSingleModels.construct G fields). unfold ArithmeticRawSingleModelSyntax.inputs,fields;cbn [nth].
   apply and_intro;[eapply and_left;exact S|apply and_intro;[eapply and_left;do 2 eapply and_right;exact P|]].
   apply and_intro;[eapply and_left;eapply and_right;exact S|apply and_intro;[eapply and_left;do 2 eapply and_right;exact S|]].
   apply and_intro;[eapply and_left;do 3 eapply and_right;exact S|apply and_intro;[do 4 eapply and_right;exact S|]].
   eapply and_left;do 4 eapply and_right;exact P. }
 apply (W.introduce _ _ _ _ _ _ c);eapply ArithmeticFactTransport.transport;[|do 6 eapply and_right;exact P].
 split;[apply eq_reflexivity|split;[exact EQ|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition with_model G P B V Y Z n I u t s v O N J x c W0 R0 L H K
 (C:derives G (A.covering P B V)) (BW:derives G (Le W0 B)) (BL:derives G (Le L Y))
 (S:derives G (source W0 R0 L H n I u t s))
 (RP:derives G (R.point B V Y Z n (ext I u) t v O N J x c))
 (HM:derives G (ArithmeticHereditaryFacts.model Y O (Succ B) K (Succ Y))):derives G (A.readable P n s v).
Proof.
 pose proof (and_left _ _ _ RP) as MO.
 pose proof (and_left _ _ _ S) as MR.
 eapply A.transport;[exact C|exact MO|eapply and_left;eapply and_right;exact RP|].
 eapply identify;[|exact RP]. apply and_intro;[exact MO|apply and_intro;[exact HM|apply and_intro]].
 - eapply ArithmeticHereditaryCarrier.two_model_fact;[exact BL|exact BW|exact MR|exact MO|eapply and_left;eapply and_right;exact S|exact HM|eapply and_left;do 2 eapply and_right;exact S].
 - apply and_intro;eapply ArithmeticModelCarrier.original_fact;[exact BW|exact MR|exact MO|eapply and_left;do 3 eapply and_right;exact S|exact BW|exact MR|exact MO|do 4 eapply and_right;exact S].
Defined.
Definition at_point G P B V Y Z n I u t s v O N J x c W0 R0 L H
 (C:derives G (A.covering P B V)) (BW:derives G (Le W0 B)) (BL:derives G (Le L Y))
 (S:derives G (source W0 R0 L H n I u t s)) (RP:derives G (R.point B V Y Z n (ext I u) t v O N J x c)):
 derives G (A.readable P n s v).
Proof.
 pose proof (renaming _ _ Datatypes.S C) as PC;rewrite A.covering_rename in PC.
 pose proof (renaming _ _ Datatypes.S BW) as PW;pose proof (renaming _ _ Datatypes.S BL) as PL.
 pose proof (renaming _ _ Datatypes.S S) as PS;rewrite source_rename in PS.
 pose proof (renaming _ _ Datatypes.S RP) as PR;unfold ext in PR;rewrite R.point_rename,binary_rename in PR.
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G Y O (Succ B) (Succ Y))|].
 unfold shift_formula;rewrite A.readable_rename.
 eapply with_model;[relax PC|relax PW|relax PL|relax PS|relax PR|eapply and_right;apply here].
Defined.
Definition from_package G P K B V Y Z n I u t s v W0 R0 L H
 (C:derives G (A.covering P B V)) (BW:derives G (Le W0 B)) (BL:derives G (Le L Y))
 (S:derives G (source W0 R0 L H n I u t s)) (HP:derives G (R.package K B V Y Z n (ext I u) t v)):
 derives G (A.readable P n s v).
Proof.
 pose proof (push 5 K G _ C) as PC;unfold raise in PC;rewrite A.covering_rename in PC.
 pose proof (push 5 K G _ BW) as PW;pose proof (push 5 K G _ BL) as PL.
 pose proof (push 5 K G _ S) as PS;unfold raise in PS;rewrite source_rename in PS.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;rewrite A.readable_rename.
 eapply at_point;[relax PC|relax PW|relax PL|relax PS|].
 unfold ext;rewrite <-binary_rename;apply here.
Defined.
Theorem classifier G P B V M Y D O N H K J r n I u t s c T v d E W0 R0 L U
 (C:derives G (A.covering P (F.original B V M Y D) (F.normal B V M Y D)))
 (BW:derives G (Le W0 (F.original B V M Y D))) (BL:derives G (Le L (F.raw B V M Y D)))
 (S:derives G (source W0 R0 L U n I u t s))
 (HI:derives G (ArithmeticJointReadbackReplacementInput.input B V M Y D O N H K J true r n (Succ n) (ext I u) E t c T v d)):
 derives G (A.readable P n s v).
Proof.
 eapply from_package;[exact C|exact BW|exact BL|exact S|].
 eapply ArithmeticJointReadbackExport.construct;exact (ArithmeticJointReadbackUniformReplacement.construct
 G B V M Y D O N H K J true r n (Succ n) (ext I u) E t c T v d HI).
Qed.
End ArithmeticTypedSourceClassifierReadback.
Print Assumptions ArithmeticTypedSourceClassifierReadback.classifier.
