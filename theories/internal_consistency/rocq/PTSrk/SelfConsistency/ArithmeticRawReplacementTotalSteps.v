(** Discharge every original Scope branch. Both annotated subterms strictly decrease the source code; binder witnesses are constructed by the existing iterated-environment law. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse ArithmeticRawReplacementTotalTransport ArithmeticRawReplacementTotalLeaves ArithmeticRawReplacementTotalBinders ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments.
Module ArithmeticRawReplacementTotalSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse.ArithmeticRawReplacementTotalUse ArithmeticRawReplacementTotalTransport.ArithmeticRawReplacementTotalTransport ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments.
Definition leaf_step G variable P n k d L t (HM:derives G (conditions P))
 (HT:derives G (source P (Add k d) t)) (HL:derives G (lifted_scoped P (Add n d) (Add k d) L)) :
 branch (leaf_clause variable) G (source_bound P) (source_table P) (Succ (source_bound P))
 (invoke Scope [Add k d;t]) (certificate P (Add k d) (Add n d) L t).
Proof.
 pose proof (push 3 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 3 (source_bound P) G _ HT) as PT;unfold raise in PT;rewrite source_rename in PT;cbn [rename_term] in PT.
 pose proof (push 3 (source_bound P) G _ HL) as PL;unfold raise in PL;rewrite lifted_scoped_rename in PL;cbn [rename_term] in PL.
 unfold branch;rewrite leaf_size;unfold raise;rewrite certificate_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (leaf_clause variable) (source_table P) (Succ (source_bound P)) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [Add k d;t] 0 (leaf_head variable) (here _ _)) as Hcontext;
 pose proof (argument C (leaf_clause variable) (source_table P) (Succ (source_bound P)) Scope [Var 0;unary (leaf_tag variable) (Var 1)] [Add k d;t] 1 (leaf_head variable) (here _ _)) as HI;
 pose proof (leaf_natural C variable (source_table P) (Succ (source_bound P)) (invoke Scope [Add k d;t]) (here _ _)) as Hnum;
 pose proof (leaf_guard C variable (source_table P) (Succ (source_bound P)) (invoke Scope [Add k d;t]) (here _ _)) as Hguard end.
 rewrite leaf_size in Hcontext,HI;cbn [nth] in Hcontext,HI.
 match goal with |-derives ?C _=>assert (HF:derives C (source (up_parameters 3 P) (Add (up 3 k) (up 3 d)) (unary (leaf_tag variable) (Var 1)))) end.
 - eapply ArithmeticFactTransport.transport;[|relax PT]. split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]].
 - eapply input_equal;[exact HI|]. destruct variable.
   + eapply ArithmeticRawReplacementTotalLeaves.variable;[relax PM|exact HF|relax PL|exact Hnum|].
     eapply right_equality;[exact Hcontext|exact Hguard].
   + eapply ArithmeticRawReplacementTotalLeaves.sort_value;[relax PM|exact HF|relax PL|exact Hnum].
Defined.
Definition node_step G q P n k E d L t (HM:derives G (conditions P)) (HP:derives G (before (property P) t))
 (HE:derives G (base_scoped P n k E)) (HT:derives G (source P (Add k d) t))
 (HL:derives G (lifted_scoped P (Add n d) (Add k d) L)) (HR:derives G (represented P d E L)) :
 branch (node_clause q) G (source_bound P) (source_table P) (Succ (source_bound P))
 (invoke Scope [Add k d;t]) (certificate P (Add k d) (Add n d) L t).
Proof.
 pose proof (push 3 (source_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM;cbn [rename_term] in PM.
 pose proof (push 3 (source_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP;cbn [rename_term] in PP.
 pose proof (push 3 (source_bound P) G _ HE) as PE;unfold raise in PE;rewrite base_scoped_rename in PE;cbn [rename_term] in PE.
 pose proof (push 3 (source_bound P) G _ HT) as PT;unfold raise in PT;rewrite source_rename in PT;cbn [rename_term] in PT.
 pose proof (push 3 (source_bound P) G _ HL) as PL;unfold raise in PL;rewrite lifted_scoped_rename in PL;cbn [rename_term] in PL.
 pose proof (push 3 (source_bound P) G _ HR) as PR;unfold raise in PR;rewrite represented_rename in PR;cbn [rename_term] in PR.
 unfold branch;rewrite node_size;unfold raise;rewrite certificate_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C (node_clause q) (source_table P) (Succ (source_bound P)) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [Add k d;t] 0 (node_head q) (here _ _)) as Hcontext;
 pose proof (argument C (node_clause q) (source_table P) (Succ (source_bound P)) Scope [Var 0;binary (tag q) (Var 1) (Var 2)] [Add k d;t] 1 (node_head q) (here _ _)) as HI;
 pose proof (first_scope C q (source_table P) (Succ (source_bound P)) (invoke Scope [Add k d;t]) (here _ _)) as HA;
 pose proof (second_scope C q (source_table P) (Succ (source_bound P)) (invoke Scope [Add k d;t]) (here _ _)) as HB end.
 rewrite node_size in Hcontext,HI;cbn [nth] in Hcontext,HI.
 eapply input_equal;[exact HI|].
 eapply ArithmeticRawReplacementTotalBinders.node;[relax PM|relax PE| |relax PL|relax PR| | |].
 - eapply ArithmeticFactTransport.transport;[|relax PT]. split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]].
 - eapply use_at;[eapply prior_value;[relax PP|eapply right_equality;[exact HI|apply first_bound]]|relax PE| |relax PR|relax PL].
   eapply two_equal;[exact Hcontext|apply eq_reflexivity|exact HA].
 - eapply prior_value;[relax PP|eapply right_equality;[exact HI|apply second_bound]].
 - eapply two_equal;[apply next_equal;exact Hcontext|apply eq_reflexivity|exact HB].
Defined.

End ArithmeticRawReplacementTotalSteps.
