(** Derive source and intermediate scopes in the fixed input model, construct offset witnesses and transport head prefixes with exact counts. Binder context arithmetic is proved in EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticHeadOffsetSetup ArithmeticHeadOffsetOperations ArithmeticHeadOffset ArithmeticHeadPathScope ArithmeticStandardScopes ArithmeticWeakOffsetSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetShiftTotality ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticReadbackScopeBounds ArithmeticStandardProgram ArithmeticHeadPathProgram ArithmeticNormalizedFacts.
Module ArithmeticStandardOffsetCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax.

Definition scope_model G P (HM:derives G (conditions P)) : derives G (model (scope_bound P) (scope_table P) (Succ (scope_bound P))).
Proof. exact (ArithmeticHeadOffsetSetup.input_model G (head_setup P) (insertion_conditions G P HM)). Defined.
Definition source_model G P (HM:derives G (conditions P)) : derives G (model (src_bound P) (src_original P) (Succ (src_bound P))).
Proof. exact (ArithmeticHeadOffsetSetup.source_model G (head_setup P) (insertion_conditions G P HM)). Defined.
Definition source_auxiliary G P (HM:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))).
Proof. exact (ArithmeticHeadOffsetSetup.source_auxiliary G (head_setup P) (insertion_conditions G P HM)). Defined.
Definition weak_conditions G P (HM:derives G (conditions P)) : derives G (ArithmeticWeakOffsetSetup.conditions (weak_setup P)).
Proof. exact (ArithmeticHeadOffsetSetup.weak_conditions G (head_setup P) (insertion_conditions G P HM)). Defined.
Definition offset_model G P (HM:derives G (conditions P)) : derives G (ArithmeticOffsetShiftProgram.model (offset_bound P) (offset_syntax P) (Succ (offset_bound P)) (offset_table P) (Succ (offset_bound P))).
Proof. exact (ArithmeticWeakOffsetSetup.offset_model G (weak_setup P) (weak_conditions G P HM)). Defined.
Definition source_scope G P n t j u (HM:derives G (conditions P))
 (HF:derives G (source P n t j u)) (HS:derives G (scope P n u)) : derives G (scope P n t).
Proof. exact (ArithmeticStandardScopes.source_scope G (old_standard_bound P) (old_standard_table P)
 (old_path_bound P) (old_path_table P) (src_bound P) (src_aux P) (src_bound P) (src_original P)
 (scope_bound P) (scope_table P) u n t j
 (source_model G P HM) (scope_model G P HM) (source_auxiliary G P HM) (source_path G P HM) (source_standard G P HM)
 (weak_scope_capacity G P HM) (scope_capacity G P HM) HF HS). Defined.
Definition new_offset G P n k e t (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HD:derives G (Le e (src_bound P)))
 (HS:derives G (scope P n t)) : derives G (ArithmeticOffsetShiftOutputSyntax.certificate (offset_bound P) (offset_table P) e n k t).
Proof.
 pose (Q:=ArithmeticWeakOffsetSetup.substitution_setup (weak_setup P)).
 pose proof (ArithmeticWeakOffsetSetup.substitution_conditions G (weak_setup P) (weak_conditions G P HM)) as MQ.
 exact (ArithmeticOffsetShiftTotality.shift_total G (scope_bound P) (scope_table P) (offset_bound P) (offset_syntax P) (offset_table P) e n k t
 (scope_model G P HM)
 (ArithmeticOffsetShiftCoherenceSetup.original_model G (ArithmeticOffsetSubstitutionSetup.coherence Q) (ArithmeticOffsetSubstitutionSetup.coherence_conditions G Q MQ))
 (offset_model G P HM) (ArithmeticOffsetSubstitutionSetup.offset_capacity G Q MQ)
 (ArithmeticHeadOffsetOperations.depth_bound G (head_setup P) e (insertion_conditions G P HM) HD) HK HS). Defined.
Definition head_transport G P n k e t j u a b (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HD:derives G (Le e (src_bound P)))
 (HF:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) n t j u))
 (HS:derives G (scope P n u)) (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b)) :
 derives G (ArithmeticHeadPathProgram.fact (new_path_bound P) (new_path_table P) (Add n e) a j b).
Proof. exact (ArithmeticHeadOffset.transport G (head_setup P) (old_path_bound P) (old_path_table P)
 (new_path_bound P) (new_path_table P) j n k e t u a b (insertion_conditions G P HM)
 (source_path G P HM) (target_path G P HM) (path_capacity G P HM) HK HD
 (ArithmeticHeadPathScope.source_scope G (old_path_bound P) (old_path_table P) (src_bound P) (src_aux P) (src_bound P) (src_original P)
 (scope_bound P) (scope_table P) n t j u (source_model G P HM) (scope_model G P HM) (source_auxiliary G P HM) (source_path G P HM) (weak_scope_capacity G P HM) HF HS)
 HF HI HO). Defined.
Definition next_add G q n e : derives G (Eq (Add (next q n) e) (next q (Add n e))).
Proof. destruct q;first [apply left_successor|apply eq_reflexivity]. Defined.
Definition intermediate_scope G P q n t h a b i j x y (HM:derives G (conditions P))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) n t h (binary (tag q) a b)))
 (HA:derives G (source P n a i x)) (HB:derives G (source P (next q n) b j y))
 (HS:derives G (scope P n (binary (tag q) x y))) : derives G (scope P n (binary (tag q) a b)).
Proof.
 pose proof (ArithmeticScopeViews.node_children G q (scope_bound P) (scope_table P) n x y (scope_model G P HM) HS) as C.
 eapply ArithmeticScopeConstructors.node;[exact (scope_model G P HM)| | |].
 - exact (source_scope G P n a i x HM HA (and_left _ _ _ C)).
 - exact (source_scope G P (next q n) b j y HM HB (and_right _ _ _ C)).
 - eapply ArithmeticReadbackScopeBounds.field_head;[exact (scope_capacity G P HM)|apply reflects|apply reflects];
   first [exact (field_bound G (old_path_table P) (Succ (old_path_bound P)) Context [n;t;h;binary (tag q) a b] 0 HP)
   |exact (field_bound G (old_path_table P) (Succ (old_path_bound P)) Context [n;t;h;binary (tag q) a b] 3 HP)].
Defined.

End ArithmeticStandardOffsetCarrier.
