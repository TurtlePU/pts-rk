(** Bounded replacement resources are preserved by both annotated child
    calls. Binder lifts have derived envelopes, scope and entry witnesses. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeBudget ArithmeticEnvironmentCodeEnvelope
 ArithmeticEnvironmentMapScopeSyntax ArithmeticEnvironmentMapScope ArithmeticEnvironmentNodesPreservation ArithmeticEnvironmentLookupReconstruction ArithmeticReplacementNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeSetup.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticExponentLaws.
Module ArithmeticReplacementCodeReserves.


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
Import ArithmeticReplacementCodeSetup.ArithmeticReplacementCodeSetup.

Definition reserves P K L C n l s e:=And (Le (Add n s) K)
 (And (Le (Add l s) L) (Le (ArithmeticReplacementCodeBudget.budget (cost P K L) e s) C)).
Lemma reserves_rename P K L C n l s e f : rename_formula f (reserves P K L C n l s e)=
 reserves (rename_parameters f P) (rename_term f K) (rename_term f L) (rename_term f C) (rename_term f n) (rename_term f l) (rename_term f s) (rename_term f e).
Proof. reflexivity. Qed.
Lemma reserves_subst P K L C n l s e f : subst_formula f (reserves P K L C n l s e)=
 reserves (subst_parameters f P) (subst_term f K) (subst_term f L) (subst_term f C) (subst_term f n) (subst_term f l) (subst_term f s) (subst_term f e).
Proof. reflexivity. Qed.
Definition source_context G P K L C n l s e (HR:derives G (reserves P K L C n l s e)) : derives G (Le (Add n s) K).
Proof. eapply and_left;exact HR. Defined.
Definition source_length G P K L C n l s e (HR:derives G (reserves P K L C n l s e)) : derives G (Le (Add l s) L).
Proof. eapply and_left;eapply and_right;exact HR. Defined.
Definition source_budget G P K L C n l s e (HR:derives G (reserves P K L C n l s e)) : derives G (Le (ArithmeticReplacementCodeBudget.budget (cost P K L) e s) C).
Proof. eapply and_right;eapply and_right;exact HR. Defined.
Definition context_bound G P K L C n l s e (HR:derives G (reserves P K L C n l s e)) : derives G (Le n K).
Proof. eapply transitive;[apply extend_right|exact (source_context G P K L C n l s e HR)]. Defined.
Definition length_bound G P K L C n l s e (HR:derives G (reserves P K L C n l s e)) : derives G (Le l L).
Proof. eapply transitive;[apply extend_right|exact (source_length G P K L C n l s e HR)]. Defined.
Definition successor_sum G n s (HS:derives G (Le (Succ Zero) s)) : derives G (Le (Succ n) (Add n s)).
Proof. eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 apply ArithmeticAdditionOrder.right_monotone;exact HS. Defined.
Definition context_next G P K L C n l s e (HS:derives G (Le (Succ Zero) s)) (HR:derives G (reserves P K L C n l s e)) : derives G (Le (Succ n) K).
Proof. eapply transitive;[apply successor_sum;exact HS|exact (source_context G P K L C n l s e HR)]. Defined.
Definition length_next G P K L C n l s e (HS:derives G (Le (Succ Zero) s)) (HR:derives G (reserves P K L C n l s e)) : derives G (Le (Succ l) L).
Proof. eapply transitive;[apply successor_sum;exact HS|exact (source_length G P K L C n l s e HR)]. Defined.
Definition exponent_bound G P K L C n l s e (HR:derives G (reserves P K L C n l s e)) : derives G (Le e C).
Proof. eapply ArithmeticReplacementCodeBudget.input_reserve;exact (source_budget G P K L C n l s e HR). Defined.
Definition reserves_count G P K L C n l s t e (HE:derives G (Eq s t))
 (HR:derives G (reserves P K L C n l s e)) : derives G (reserves P K L C n l t e).
Proof.
 pose proof (eq_subst G s t (reserves (rename_parameters Datatypes.S P) (shift_term K) (shift_term L) (shift_term C) (shift_term n) (shift_term l) (Var 0) (shift_term e))) as H.
 unfold inst in H;rewrite !reserves_subst,!parameters_inst in H;cbn [subst_term replace_zero] in H;rewrite !instantiate_shift_term in H;exact (H HE HR).
Defined.
Definition first_reserves G P K L C n l i j e (HR:derives G (reserves P K L C n l (Succ (Add i j)) e)) :
 derives G (reserves P K L C n l i e).
Proof.
 apply and_intro;[eapply transitive;[apply ArithmeticRawExponentBudget.child_first|exact (source_context G P K L C n l _ e HR)]|].
 apply and_intro;[eapply transitive;[apply ArithmeticRawExponentBudget.child_first|exact (source_length G P K L C n l _ e HR)]|].
 eapply ArithmeticReplacementCodeBudget.first_reserve;exact (source_budget G P K L C n l _ e HR).
Defined.
Definition second_reserves G P K L C q n l i j e f
 (HF:derives G (Le f (ArithmeticReplacementCodeBudget.gain (cost P K L) e)))
 (HR:derives G (reserves P K L C n l (Succ (Add i j)) e)) :
 derives G (reserves P K L C (ArithmeticBinaryConstructors.next q n) (ArithmeticBinaryConstructors.next q l) j f).
Proof.
 apply and_intro;[eapply transitive;[apply ArithmeticRawExponentBudget.child_second|exact (source_context G P K L C n l _ e HR)]|].
 apply and_intro;[eapply transitive;[apply ArithmeticRawExponentBudget.child_second|exact (source_length G P K L C n l _ e HR)]|].
 eapply ArithmeticReplacementCodeBudget.second_reserve;[exact HF|exact (source_budget G P K L C n l _ e HR)].
Defined.
Definition lift_envelope G P U K L C n l s e E F (HM:derives G (models P U K L C))
 (HS:derives G (scoped P n l E)) (HL:derives G (listed P E))
 (HF:derives G (ArithmeticRawReplacementProgram.fact U (Succ (raw_bound P)) ArithmeticRawReplacementProgram.Map [E;F]))
 (HR:derives G (reserves P K L C n l s e)) (HE:derives G (envelope e E)) : derives G
 (envelope (ArithmeticReplacementCodeBudget.gain (cost P K L) e) (binary GExtend F (unary TVar (nc 0)))).
Proof.
 eapply enlarge;[apply ArithmeticReplacementCodeBudget.lift_exponent;exact (length_bound G P K L C n l s e HR)|].
 eapply ArithmeticEnvironmentCodeEnvelope.raw_lift_bound;[exact (envelope_models G P U K L C HM)|exact (raw_model G (worker P U) (worker_models G P U K L C HM))|exact HS|exact HL|exact HF| |exact HE|exact (entry_positive G (worker P U) (worker_models G P U K L C HM))].
 apply ArithmeticAdditionOrder.left_monotone;exact (context_bound G P K L C n l s e HR).
Defined.
Definition lifted_bound G P K L C n l s e F (HS:derives G (Le (Succ Zero) s))
 (HR:derives G (reserves P K L C n l s e))
 (HF:derives G (envelope (ArithmeticReplacementCodeBudget.gain (cost P K L) e) F)) : derives G (Le F (Exp C)).
Proof. eapply transitive;[apply extend_right|].
 eapply transitive;[exact HF|apply ArithmeticExponentLaws.monotone].
 eapply ArithmeticReplacementCodeBudget.lifted_reserve;[exact HS|exact (source_budget G P K L C n l s e HR)]. Defined.
Definition lift_scoped G P U K L C n l s e E F (HM:derives G (models P U K L C))
 (HS:derives G (scoped P n l E))
 (HF:derives G (ArithmeticRawReplacementProgram.fact U (Succ (raw_bound P)) ArithmeticRawReplacementProgram.Map [E;F]))
 (HP:derives G (Le (Succ Zero) s)) (HR:derives G (reserves P K L C n l s e))
 (HE:derives G (envelope (ArithmeticReplacementCodeBudget.gain (cost P K L) e) (binary GExtend F (unary TVar (nc 0))))) : derives G
 (scoped P (Succ n) (Succ l) (binary GExtend F (unary TVar (nc 0)))).
Proof.
 eapply ArithmeticEnvironmentMapScope.raw_lift_scoped;[exact (scope_models G P U K L C HM)|exact (raw_model G (worker P U) (worker_models G P U K L C HM))|exact HS|exact HF|].
 eapply scope_bound;[exact HM|exact (context_next G P K L C n l s e HP HR)|exact (length_next G P K L C n l s e HP HR)|].
 eapply lifted_bound;[exact HP|exact HR|exact HE].
Defined.
End ArithmeticReplacementCodeReserves.
Print Assumptions ArithmeticReplacementCodeReserves.second_reserves.
Print Assumptions ArithmeticReplacementCodeReserves.lift_envelope.
Print Assumptions ArithmeticReplacementCodeReserves.lift_scoped.
