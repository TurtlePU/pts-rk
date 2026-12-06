(** Assemble the beta-ready Standard result from the proved counted substitution and actual head prefixes. The beta descriptor and its head step, contractum scope, and body scope are derived; only source facts, genuine model certificates and numerical capacities remain. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedSubstitutionModels ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds ArithmeticCountedStandardSubstitution ArithmeticCountedReplacementSyntax ArithmeticBetaPrefix ArithmeticStandardExtensionBudget ArithmeticStandardBoundedPrefix ArithmeticModelCarrier ArithmeticRawSubstitutionStatic ArithmeticSubstitutionScope ArithmeticScopeCarrier ArithmeticNormalizedProgram ArithmeticHeadPathProgram ArithmeticStandardBounds.
Module ArithmeticStandardBetaReady.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup.

Definition raw_to_common G P op xs (HM:derives G (conditions P))
 (HC:derives G (Le (raw_source_bound P) (common_bound P)))
 (HF:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) op xs)) :
 derives G (fact (common_table P) (Succ (common_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G (raw_source_bound P) (common_bound P) (raw_source_table P) (common_table P) op xs HC (ArithmeticCountedSubstitutionModels.raw_source_model G P HM) (common_original G P HM) HF). Defined.
Definition raw_to_sub G P op xs (HM:derives G (conditions P))
 (HF:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) op xs)) :
 derives G (fact (sub_table P) (Succ (sub_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G (raw_source_bound P) (sub_bound P) (raw_source_table P) (sub_table P) op xs
 (ArithmeticRawSubstitutionStatic.source_to_target G (ArithmeticCountedSubstitutionModels.raw P) (ArithmeticCountedSubstitutionModels.raw_static G P HM))
 (ArithmeticCountedSubstitutionModels.raw_source_model G P HM) (ArithmeticCountedSubstitutionModels.sub_model G P HM) HF). Defined.
Definition output_scope G P n b u a (HM:derives G (conditions P))
 (CR:derives G (Le (raw_source_bound P) (common_bound P)))
 (CS:derives G (Le (ArithmeticScopeCarrier.scope_limit (sub_bound P)) (common_bound P)))
 (HB:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [Succ n;b]))
 (HU:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n;u]))
 (HS:derives G (fact (sub_table P) (Succ (sub_bound P)) Substitute [Zero;u;b;a])) :
 derives G (fact (common_table P) (Succ (common_bound P)) Scope [n;a]).
Proof. exact (ArithmeticSubstitutionScope.scope_substitute G (sub_bound P) (common_bound P) (sub_table P) (common_table P) n Zero u b a CS
 (ArithmeticCountedSubstitutionModels.sub_model G P HM) (common_original G P HM) (ArithmeticOrderDeductions.zero G n)
 (raw_to_sub G P Scope [Succ n;b] HM HB) (raw_to_common G P Scope [n;u] HM CR HU) HS). Defined.
Definition beta_head G P n ann body arg a (HM:derives G (conditions P))
 (CR:derives G (Le (raw_source_bound P) (common_bound P)))
 (CS:derives G (Le (ArithmeticScopeCarrier.scope_limit (sub_bound P)) (common_bound P)))
 (HA:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n;ann]))
 (HB:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [Succ n;body]))
 (HU:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n;arg]))
 (HS:derives G (fact (sub_table P) (Succ (sub_bound P)) Substitute [Zero;arg;body;a]))
 (CA:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.AShape [atom TSort]) (normal_bound P)))
 (CN:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.NShape [ArithmeticBetaPrefix.filler]) (normal_bound P)))
 (CW:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;ArithmeticBetaPrefix.redex ann body arg;ArithmeticBetaPrefix.marker;a]) (normal_bound P)))
 (CZ:derives G (Le (ArithmeticHeadPathProgram.query n a Zero a) (path_bound P)))
 (CH:derives G (Le (ArithmeticHeadPathProgram.query n (ArithmeticBetaPrefix.redex ann body arg) (Succ Zero) a) (path_bound P))) :
 derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n (ArithmeticBetaPrefix.redex ann body arg) (Succ Zero) a).
Proof.
 eapply ArithmeticBetaPrefix.head;
 [exact (common_normal G P HM)|exact (target_path G P HM)| |exact CA|exact CN| | | | | |exact CW|exact CZ|exact CH].
 - exact (ArithmeticStandardBounds.source_cover G _ _ (path_capacity G P HM)).
 - exact (raw_to_common G P Scope [n;ann] HM CR HA).
 - exact (raw_to_common G P Scope [Succ n;body] HM CR HB).
 - exact (raw_to_common G P Scope [n;arg] HM CR HU).
 - exact (ArithmeticModelCarrier.original_fact G (sub_bound P) (common_bound P) (sub_table P) (common_table P) Substitute [Zero;arg;body;a]
   (ArithmeticScopeCarrier.carrier_bound G _ _ CS) (ArithmeticCountedSubstitutionModels.sub_model G P HM) (common_original G P HM) HS).
 - exact (output_scope G P n body arg a HM CR CS HB HU HS).
Defined.
Definition with_function_prefix G P n t f ann body arg c v h hf i l z a b
 (HM:derives G (conditions P))
 (CR:derives G (Le (raw_source_bound P) (common_bound P)))
 (CS:derives G (Le (ArithmeticScopeCarrier.scope_limit (sub_bound P)) (common_bound P)))
 (HA:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n;ann]))
 (HU:derives G (ArithmeticCountedReplacementSyntax.base_scope P n arg))
 (HV:derives G (ArithmeticCountedReplacementSyntax.base_scope P n v))
 (PU:derives G (ArithmeticCountedReplacementSyntax.base_standard P n arg l v))
 (SC:derives G (ArithmeticCountedStandardSyntax.scope P n c))
 (PB:derives G (ArithmeticCountedStandardSyntax.source P n body i c))
 (HZ:derives G (ArithmeticCountedStandardSyntax.size P c z))
 (HI:derives G (ArithmeticCountedStandardSyntax.substituted P Zero arg body a))
 (HO:derives G (ArithmeticCountedStandardSyntax.substituted P Zero v c b))
 (H0:derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n t h (binary TApp f arg)))
 (H1:derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n (binary TApp f arg) hf (ArithmeticBetaPrefix.redex ann body arg)))
 (CA:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.AShape [atom TSort]) (normal_bound P)))
 (CN:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.NShape [ArithmeticBetaPrefix.filler]) (normal_bound P)))
 (CW:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;ArithmeticBetaPrefix.redex ann body arg;ArithmeticBetaPrefix.marker;a]) (normal_bound P)))
 (CZ:derives G (Le (ArithmeticHeadPathProgram.query n a Zero a) (path_bound P)))
 (CH:derives G (Le (ArithmeticHeadPathProgram.query n (ArithmeticBetaPrefix.redex ann body arg) (Succ Zero) a) (path_bound P)))
 (BC:derives G (Le (ArithmeticStandardExtensionBudget.beta_charge h hf i l z) (normal_bound P))) :
 derives G (ArithmeticStandardBoundedPrefix.result (standard_bound P) (standard_table P) n t b (ArithmeticStandardExtensionBudget.beta_charge h hf i l z)).
Proof.
 pose proof (ArithmeticCountedSubstitutionModels.source_scope G P (Succ n) body i c HM PB SC) as SB.
 pose proof (beta_head G P n ann body arg a HM CR CS HA SB HU HI CA CN CW CZ CH) as H2.
 pose proof (ArithmeticCountedStandardSubstitution.original_transport G P n Zero arg v l body i c z a b HM (ArithmeticOrderDeductions.zero G n) HU HV PU SC PB HZ HI HO) as HR.
 eapply (ArithmeticStandardBoundedPrefix.beta_prefixes G (normal_bound P) (normal_table P) (path_bound P) (path_table P) (standard_bound P) (standard_table P) n t (binary TApp f arg) (ArithmeticBetaPrefix.redex ann body arg) a b h hf i l z);
 [exact (target_path G P HM)|exact (target_standard G P HM)|exact (path_capacity G P HM)|exact (standard_capacity G P HM)|exact BC| |exact H0|exact H1|exact H2|exact HR].
 eapply transitive;[apply reflects;exact (field_bound G (sub_table P) (Succ (sub_bound P)) Substitute [Zero;v;c;b] 3 HO)|exact (ArithmeticCountedStandardBounds.normal_sub G P HM)].
Defined.

End ArithmeticStandardBetaReady.
