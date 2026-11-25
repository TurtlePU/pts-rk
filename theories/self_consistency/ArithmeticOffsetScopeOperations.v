(** Export original source facts and derive original Scope for zero and successor offsets, with explicit completion bounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticInterchangeCarrier ArithmeticOffsetShiftCases ArithmeticShiftConstructors ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticOffsetShiftEnvelopes ArithmeticModelCarrier ArithmeticShiftScope ArithmeticOffsetShiftZero ArithmeticOffsetShiftCoherenceSyntax.
Module ArithmeticOffsetScopeOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Definition limit W:=invoke Scope [Add W W;W].
Lemma limit_rename W f : rename_term f (limit W)=limit (rename_term f W).
Proof. unfold limit;rewrite invoke_rename;reflexivity. Qed.
Definition source_bound G P B (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P))) : derives G (Le B (offset_bound P)).
Proof. eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.carrier_bound|exact HC]. Defined.
Definition export_source G P B A op xs (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (HF:derives G (fact A (Succ B) op xs)) : derives G (fact (completion_table P) (Succ (completion_bound P)) op xs).
Proof. eapply ArithmeticModelCarrier.original_fact;[|exact MA|exact (completion_model G P HM)|exact HF].
 eapply transitive;[exact (source_bound G P B HC)|apply ArithmeticInterchangeCarrier.carrier_bound;exact (completion_capacity G P HM)]. Defined.
Definition scope_head G P m u (HC:derives G (Le (limit (offset_bound P)) (completion_bound P)))
 (HN:derives G (Le m (Add (offset_bound P) (offset_bound P)))) (HU:derives G (Le u (offset_bound P))) :
 derives G (Le (invoke Scope [m;u]) (completion_bound P)).
Proof. eapply transitive;[|exact HC].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HU|apply reflexive]]]. Defined.
Definition source_length G P B A n t (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (HF:derives G (fact A (Succ B) Scope [n;t])) : derives G (Le n (offset_bound P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G A (Succ B) Scope [n;t] 0 HF)|exact (source_bound G P B HC)]. Defined.
Definition zero_value G P B A n k t u (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (HF:derives G (fact A (Succ B) Scope [n;t])) (HU:derives G (renamed P k Zero t u)) :
 derives G (fact (completion_table P) (Succ (completion_bound P)) Scope [Add n Zero;u]).
Proof. eapply two_equal;[apply symmetry;apply arithmetic,addition_zero|apply symmetry;exact (ArithmeticOffsetShiftZero.zero_identity G P k t u HM HU)|exact (export_source G P B A Scope [n;t] HM MA HC HF)]. Defined.
Definition successor_value G P B A n k d t u v (HM:derives G (conditions P))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (CS:derives G (Le (limit (offset_bound P)) (completion_bound P))) (HD:derives G (Le (Succ d) B))
 (HF:derives G (fact A (Succ B) Scope [n;t]))
 (HV:derives G (fact (completion_table P) (Succ (completion_bound P)) Scope [Add n d;v]))
 (HS:derives G (shifted P k v u)) (HU:derives G (renamed P k (Succ d) t u)) :
 derives G (fact (completion_table P) (Succ (completion_bound P)) Scope [Add n (Succ d);u]).
Proof.
 eapply two_equal;[apply symmetry;apply arithmetic,addition_successor|apply eq_reflexivity|].
 eapply ArithmeticShiftScope.scope_shift;[exact (completion_model G P HM)|exact HV|exact HS|].
 eapply scope_head;[exact CS| |exact (ArithmeticOffsetShiftCoherenceSyntax.renamed_field G P k (Succ d) t u 3 HU)].
 eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.monotone;[exact (source_length G P B A n t HC HF)|eapply transitive;[exact HD|exact (source_bound G P B HC)]].
Defined.
End ArithmeticOffsetScopeOperations.
Print Assumptions ArithmeticOffsetScopeOperations.zero_value.
Print Assumptions ArithmeticOffsetScopeOperations.successor_value.
