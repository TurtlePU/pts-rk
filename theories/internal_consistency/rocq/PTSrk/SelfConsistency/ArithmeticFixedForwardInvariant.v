(** Fixed helper models and bounded raw/code/work state for forward iteration. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardSyntax ArithmeticFixedForwardModelLift ArithmeticBoundedTermNodes ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticDomainDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticNormalStepProgram.
Module ArithmeticFixedForwardInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.
Import ArithmeticFixedForwardBudget.ArithmeticFixedForwardBudget.
Import ArithmeticFixedForwardSyntax.ArithmeticFixedForwardSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition models G f (HC:derives G (conditions f)) : derives G (ArithmeticFixedForwardModels.models (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12)).
Proof. eapply and_left;exact HC. Defined.
Definition context_bound G f (HC:derives G (conditions f)) : derives G (Le (f 13) (f 0)).
Proof. eapply and_left;eapply and_right;exact HC. Defined.
Definition endpoint_bound G f (HC:derives G (conditions f)) : derives G (Le (f 14) (f 0)).
Proof. do 2 eapply and_right;exact HC. Defined.
Definition source_entry G f i t u p j (HS:derives G (state f i t u p j)) : derives G (entry f p t).
Proof. eapply and_left;exact HS. Defined.
Definition target_entry G f i t u p j (HS:derives G (state f i t u p j)) : derives G (entry f p u).
Proof. eapply and_left;eapply and_right;exact HS. Defined.
Definition clock_bound G f i t u p j (HS:derives G (state f i t u p j)) : derives G (Le (Add p i) (f 1)).
Proof. eapply and_left;do 2 eapply and_right;exact HS. Defined.
Definition work_bound G f i t u p j (HS:derives G (state f i t u p j)) : derives G (Le j (ArithmeticAffineIterationEnvelope.value (raw (f 0) (f 1)) (f 2) p)).
Proof. eapply and_left;do 3 eapply and_right;exact HS. Defined.
Definition forward G f i t u p j (HS:derives G (state f i t u p j)) : derives G (ArithmeticForwardState.state (common (f 0) (f 1) (f 2)) (f 3) (f 4) (f 5) (f 6) (f 13) t i (f 14) j u).
Proof. do 4 eapply and_right;exact HS. Defined.
Definition elapsed_bound G f i t u p j (HS:derives G (state f i t u p j)) : derives G (Le p (f 1)).
Proof. eapply transitive;[apply extend_right|exact (clock_bound G f i t u p j HS)]. Defined.
Definition count_bound G f i t u p j (HS:derives G (state f i t u p j)) : derives G (Le i (f 1)).
Proof. eapply transitive;[apply extend_left|exact (clock_bound G f i t u p j HS)]. Defined.
Definition entry_raw G f p t (HP:derives G (Le p (f 1))) (HT:derives G (entry f p t)) : derives G (Le t (raw (f 0) (f 1))).
Proof. apply (code_raw G (f 0) (f 1) p t HP);do 2 eapply and_right;exact HT. Defined.
Definition entry_scope G f p t (HT:derives G (entry f p t)) : derives G (fact (f 7) (Succ (original (f 0) (f 1) (f 2))) Scope [f 13;t]).
Proof. eapply and_left;eapply and_right;exact HT. Defined.
Definition context_raw G f (HC:derives G (conditions f)) : derives G (Le (f 13) (raw (f 0) (f 1))).
Proof. eapply transitive;[exact (context_bound G f HC)|apply seed_raw]. Defined.
Definition context_field G f (HC:derives G (conditions f)) : derives G (Le (f 13) (domain f)).
Proof. eapply transitive;[exact (context_raw G f HC)|apply raw_fields]. Defined.
Definition entry_field G f p t (HP:derives G (Le p (f 1))) (HT:derives G (entry f p t)) : derives G (Le t (domain f)).
Proof. eapply transitive;[exact (entry_raw G f p t HP HT)|apply raw_fields]. Defined.
Definition count_field G f i (HI:derives G (Le i (f 1))) : derives G (Le i (domain f)).
Proof. eapply transitive;[exact HI|apply count_fields]. Defined.
Definition work_field G f p j (HP:derives G (Le p (f 1)))
 (HJ:derives G (Le j (ArithmeticAffineIterationEnvelope.value (raw (f 0) (f 1)) (f 2) p))) : derives G (Le j (domain f)).
Proof. eapply transitive;[exact (ArithmeticFixedForwardBudget.work_bound G (f 0) (f 1) (f 2) p j HP HJ)|apply work_fields]. Defined.
Definition assignment_bounds G f i t u p j (HS:derives G (state f i t u p j)) : forall z,z<4->derives G (Le (values t u p j z) (domain f)).
Proof. pose proof (elapsed_bound G f i t u p j HS) as HP.
 intros [|[|[|[|z]]]] Hz;try lia;cbn [values].
 - exact (work_field G f p j HP (work_bound G f i t u p j HS)).
 - exact (count_field G f p HP).
 - exact (entry_field G f p u HP (target_entry G f i t u p j HS)).
 - exact (entry_field G f p t HP (source_entry G f i t u p j HS)).
Defined.
Definition remaining_step_bound G f i t u p j (HS:derives G (state f i t u p j)) : derives G (Le i (step (f 0) (f 1) (f 2))).
Proof. eapply transitive;[exact (count_bound G f i t u p j HS)|apply count_step]. Defined.
Definition endpoint_step_bound G f (HC:derives G (conditions f)) : derives G (Le (f 14) (step (f 0) (f 1) (f 2))).
Proof. eapply transitive;[exact (endpoint_bound G f HC)|apply seed_step]. Defined.
Definition advance_clock G p i a I (HP:derives G (Le (Add p i) I)) (HE:derives G (Eq i (Succ a))) : derives G (Le (Add (Succ p) a) I).
Proof. eapply left_equality;[|exact HP].
 eapply transitivity;[apply addition_right;exact HE|].
 eapply transitivity;[apply arithmetic,addition_successor|apply symmetry,left_successor]. Defined.
Definition smaller G i a (HE:derives G (Eq i (Succ a))) : derives G (Le (Succ a) i).
Proof. eapply right_equality;[apply symmetry;exact HE|apply reflexive]. Defined.
Definition entry_nodes G f p t (HP:derives G (Le p (f 1))) (HT:derives G (entry f p t)) : derives G (ArithmeticBoundedTermNodes.entry (counts (f 0) (f 1) (f 2)) (f 12) (nodes (f 0) (f 1)) t).
Proof. eapply ArithmeticBoundedTermNodes.enlarge;[apply ArithmeticQuadraticEnvelope.monotone;[apply reflexive|exact HP]|eapply and_left;exact HT]. Defined.
Definition advance_entry G f p t u (HC:derives G (conditions f))
 (HP:derives G (Le (Succ p) (f 1)))
 (HF:derives G (ArithmeticNormalStepProgram.fact (step (f 0) (f 1) (f 2)) (f 11) ArithmeticNormalStepProgram.Step [f 13;t;u]))
 (HT:derives G (entry f p t)) : derives G (entry f (Succ p) u).
Proof. pose proof (models G f HC) as HM;apply and_intro.
 - eapply (ArithmeticNormalNodeEnvelope.step G (original (f 0) (f 1) (f 2)) (f 7) (step (f 0) (f 1) (f 2)) (f 8) (step (f 0) (f 1) (f 2)) (f 11) (counts (f 0) (f 1) (f 2)) (f 12) (f 0) p (f 1));
   [exact (ArithmeticFixedForwardModels.node_models G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) HM)|exact HP|exact HF|eapply and_left;exact HT].
 - eapply (ArithmeticUniformNormalCodeStep.step G (original (f 0) (f 1) (f 2)) (f 7) (step (f 0) (f 1) (f 2)) (f 8) (step (f 0) (f 1) (f 2)) (f 11) (counts (f 0) (f 1) (f 2)) (f 12) (context (f 0) (f 1)) (nodes (f 0) (f 1)) (seed (f 0)) p (f 1));
   [exact (ArithmeticFixedForwardModels.code_models G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) HM)|exact HP| | |exact HF|eapply and_right;exact HT].
   + apply context_room;exact (context_bound G f HC).
   + apply (entry_nodes G f p t);[apply forget_successor;exact HP|exact HT].
Defined.
End ArithmeticFixedForwardInvariant.
Print Assumptions ArithmeticFixedForwardInvariant.advance_entry.
Print Assumptions ArithmeticFixedForwardInvariant.assignment_bounds.
