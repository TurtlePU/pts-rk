(** Actual original Scope clauses discharge the source-code induction. Both annotated children and all binder replacement computations remain explicit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionCarrier ArithmeticRawSubstitutionLeaves ArithmeticRawSubstitutionBinders ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticShiftNodeSquare.
Module ArithmeticRawSubstitutionSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionCarrier.ArithmeticRawSubstitutionCarrier ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments.
Definition leaf_step G variable P n k d v t (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (source P n t)) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v)) :
 branch (leaf_clause variable) G (source_bound P) (source_table P) (Succ (source_bound P)) (invoke Scope [Succ n;t]) (certificate P n k v t).
Proof.
 pose proof (push 3 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (source_bound P) G _ HK) as PK.
 pose proof (push 3 (source_bound P) G _ HS) as PS;unfold raise in PS;rewrite source_rename in PS.
 pose proof (push 3 (source_bound P) G _ HV) as PV;unfold raise in PV;rewrite scoped_rename in PV.
 pose proof (push 3 (source_bound P) G _ HR) as PR;unfold raise in PR;rewrite renamed_rename in PR.
 unfold branch;rewrite leaf_size;unfold raise;rewrite certificate_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (leaf_clause variable) (source_table P) (Succ (source_bound P)) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [Succ n;t] 0 (leaf_head variable) (here _ _)) as HL;
 pose proof (argument C (leaf_clause variable) (source_table P) (Succ (source_bound P)) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [Succ n;t] 1 (leaf_head variable) (here _ _)) as HI;
 pose proof (leaf_natural C variable (source_table P) (Succ (source_bound P)) (invoke Scope [Succ n;t]) (here _ _)) as Hnum;
 pose proof (leaf_guard C variable (source_table P) (Succ (source_bound P)) (invoke Scope [Succ n;t]) (here _ _)) as Hguard
 end.
 rewrite leaf_size in HL,HI;cbn [nth] in HL,HI.
 match goal with |-derives ?C _=>assert (HF:derives C (source (up_parameters 3 P) (up 3 n) (unary (leaf_tag variable) (Var 1)))) end.
 - eapply ArithmeticFactTransport.transport;[|relax PS]. split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]].
 - eapply input_equal;[exact HI|]. destruct variable.
   + eapply ArithmeticRawSubstitutionLeaves.variable;[relax PM|relax PK|exact HF|relax PV|relax PR|exact Hnum|].
     eapply right_equality;[exact HL|exact Hguard].
   + eapply (ArithmeticRawSubstitutionLeaves.copy _ false);[relax PM|relax PK|exact HF|relax PV|relax PR|exact Hnum|apply eq_reflexivity]. Defined.
Definition node_step G q P n k d v t (HM:derives G (conditions P)) (HP:derives G (before (property P) t))
 (HK:derives G (Le k n)) (HD:derives G (Le d n)) (HS:derives G (source P n t)) (HV:derives G (scoped P n v)) (HR:derives G (renamed P d v)) :
 branch (node_clause q) G (source_bound P) (source_table P) (Succ (source_bound P)) (invoke Scope [Succ n;t]) (certificate P n k v t).
Proof.
 pose proof (push 3 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 3 (source_bound P) G _ HK) as PK.
 pose proof (push 3 (source_bound P) G _ HD) as PD.
 pose proof (push 3 (source_bound P) G _ HS) as PS;unfold raise in PS;rewrite source_rename in PS.
 pose proof (push 3 (source_bound P) G _ HV) as PV;unfold raise in PV;rewrite scoped_rename in PV.
 pose proof (push 3 (source_bound P) G _ HR) as PR;unfold raise in PR;rewrite renamed_rename in PR.
 unfold branch;rewrite node_size;unfold raise;rewrite certificate_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (node_clause q) (source_table P) (Succ (source_bound P)) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [Succ n;t] 0 (node_head q) (here _ _)) as HL;
 pose proof (argument C (node_clause q) (source_table P) (Succ (source_bound P)) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [Succ n;t] 1 (node_head q) (here _ _)) as HI;
 pose proof (first_scope C q (source_table P) (Succ (source_bound P)) (invoke Scope [Succ n;t]) (here _ _)) as HA;
 pose proof (second_scope C q (source_table P) (Succ (source_bound P)) (invoke Scope [Succ n;t]) (here _ _)) as HB
 end.
 rewrite node_size in HL,HI;cbn [nth] in HL,HI.
 eapply input_equal;[exact HI|].
 eapply ArithmeticRawSubstitutionBinders.node;[relax PM|relax PK|relax PD| |relax PV|relax PR| | |].
 - eapply ArithmeticFactTransport.transport;[|relax PS]. split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]].
 - eapply use_at;[relax PM|eapply prior_value;[relax PP|eapply right_equality;[exact HI|apply first_bound]]|relax PK|relax PD| |relax PV|relax PR].
   eapply two_equal;[exact HL|apply eq_reflexivity|exact HA].
 - eapply prior_value;[relax PP|eapply right_equality;[exact HI|apply second_bound]].
 - unfold source. rewrite <-ArithmeticShiftNodeSquare.next_succ.
   eapply two_equal;[apply next_equal;exact HL|apply eq_reflexivity|exact HB]. Defined.

End ArithmeticRawSubstitutionSteps.
