(** Initialize the replacement invariant from original Scope and input
    code bounds. Actual source/environment node witnesses are constructed;
    the caller supplies an actual raw operation, not its output bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementProgram ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors ArithmeticScopedNodeWitness.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeBudget ArithmeticRawExponentBudget
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeSyntax ArithmeticNumeralDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticScopedEnvironmentListSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeSetup ArithmeticReplacementCodeSyntax ArithmeticReplacementCodeEnvelope
 ArithmeticInitialEnvironmentNodesSyntax ArithmeticScopedEnvironmentList ArithmeticFiniteSetActions ArithmeticMultiplicationOrder ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticRawEnvelopeCapacities ArithmeticHornModelSubstitution ArithmeticIteratedEnvironmentModelActions.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeBudget ArithmeticScopedNodeWitness ArithmeticRawExponentBudget ArithmeticMultiplicationOrder ArithmeticAdditionOrder ArithmeticNumericEnvelopes ArithmeticReplacementCodeReserves.
Module ArithmeticInitialRawEnvelope.



Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.

Import ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticEnvironmentCodeSyntax.ArithmeticEnvironmentCodeSyntax.
Import ArithmeticScopedEnvironmentListSyntax.ArithmeticScopedEnvironmentListSyntax.
Import ArithmeticRawEnvelopeCapacities.ArithmeticRawEnvelopeCapacities.

Definition initial_exponent B K L:=ArithmeticReplacementCodeBudget.budget
 (ArithmeticReplacementCodeBudget.lift_cost (Succ B) (Add K (Succ B)) L) (ArithmeticNumericEnvelopes.ambient B) B.
Lemma initial_exponent_rename B K L f : rename_term f (initial_exponent B K L)=initial_exponent (rename_term f B) (rename_term f K) (rename_term f L).
Proof. reflexivity. Qed.
Definition from_count G B K L C R T U H A Q n l E t u s
 (HM:derives G (models B K L C R T U H A Q))
 (HE:derives G (scoped (instance B K L C R T H A) n l E))
 (HF:derives G (ArithmeticReplacementCodeSyntax.replacement (instance B K L C R T H A) U n E t u))
 (BE:derives G (Le E B)) (BT:derives G (Le t B))
 (NK:derives G (Le (Add n B) K)) (LL:derives G (Le (Add l B) L))
 (EC:derives G (Le (initial_exponent B K L) C))
 (BS:derives G (Le s B))
 (HN:derives G (ArithmeticTermNodesProgram.fact (node_limit B K L C) H t s)) : derives G (Le u (Exp C)).
Proof.
 eapply ArithmeticReplacementCodeEnvelope.code_bound;[exact (ready G B K L C R T U H A Q HM)|].
 apply and_intro;[exact HE|].
 apply and_intro;[exact (initialize G B K L C R T U H A Q n l E HM HE BE)|].
 apply and_intro;[exact HN|].
 apply and_intro;[exact HF|].
 apply and_intro.
 - apply and_intro;[eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact BS|exact NK]|].
   apply and_intro;[eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact BS|exact LL]|].
   eapply transitive;[|exact EC].
   apply ArithmeticReplacementCodeBudget.monotone,ArithmeticMultiplicationOrder.right_monotone;exact BS.
 - apply and_intro;[eapply ArithmeticRawExponentBudget.code_smaller;[exact BE|apply ArithmeticNumericEnvelopes.value_envelope]|].
   eapply ArithmeticRawExponentBudget.code_smaller;[exact BT|apply ArithmeticNumericEnvelopes.value_envelope].
Defined.
Definition bound G B K L C R T U H A Q n l E t u
 (HM:derives G (models B K L C R T U H A Q))
 (HE:derives G (scoped (instance B K L C R T H A) n l E))
 (HT:derives G (ArithmeticCheckerFacts.fact R (Succ (syntax_limit B K L C)) Scope [l;t]))
 (HF:derives G (ArithmeticReplacementCodeSyntax.replacement (instance B K L C R T H A) U n E t u))
 (BE:derives G (Le E B)) (BT:derives G (Le t B))
 (NK:derives G (Le (Add n B) K)) (LL:derives G (Le (Add l B) L))
 (EC:derives G (Le (initial_exponent B K L) C)) : derives G (Le u (Exp C)).
Proof.
 pose proof (ArithmeticScopedNodeWitness.bounded G (syntax_limit B K L C) R (node_limit B K L C) H l t B
 (syntax_model G B K L C R T U H A Q HM) (node_model G B K L C R T U H A Q HM)
 (extend_left G _ _) HT BT) as HX0.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite models_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite scoped_rename,instance_rename in PHE;cbn [rename_term] in PHE.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticReplacementCodeSyntax.replacement_rename,instance_rename in PHF;cbn [rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S BE) as PBE;cbn [rename_formula] in PBE;cbn [rename_term] in PBE.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;cbn [rename_term] in PBT.
 pose proof (renaming _ _ Datatypes.S NK) as PNK;cbn [rename_formula] in PNK;cbn [rename_term] in PNK.
 pose proof (renaming _ _ Datatypes.S LL) as PLL;cbn [rename_formula] in PLL;cbn [rename_term] in PLL.
 pose proof (renaming _ _ Datatypes.S EC) as PEC;cbn [rename_formula] in PEC;rewrite initial_exponent_rename in PEC;cbn [rename_term] in PEC.
 eapply ex_elim;[exact HX0|].
 unfold shift_formula;cbn [rename_formula rename_term].
 eapply (from_count _ (shift_term B) (shift_term K) (shift_term L) (shift_term C) (shift_term R) (shift_term T) (shift_term U) (shift_term H) (shift_term A) (shift_term Q) (shift_term n) (shift_term l) (shift_term E) (shift_term t) (shift_term u) (Var 0));[relax PHM|relax PHE|relax PHF|relax PBE|relax PBT|relax PNK|relax PLL|relax PEC|eapply and_left;apply here|].
 match goal with |-derives ?G _=>
 refine (eq_rect _ (fun V=>derives G (ArithmeticTermNodesProgram.fact V (shift_term H) (shift_term t) (Var 0))) _ _ (node_limit_rename B K L C Datatypes.S)) end.
 eapply and_right;apply here.
Defined.
End ArithmeticInitialRawEnvelope.
Print Assumptions ArithmeticInitialRawEnvelope.bound.
