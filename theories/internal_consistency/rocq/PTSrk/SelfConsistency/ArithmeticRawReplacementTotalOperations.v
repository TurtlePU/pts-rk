(** Transport actual environment facts and original scopes to the constructed carriers. Every new head bound is derived from existing scope fields and the shared elementary envelope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionBounds ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse ArithmeticRawReplacementTotalBounds ArithmeticSharedEnvironmentCarrier ArithmeticRawReplacementProgram ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticModelCarrier ArithmeticHereditaryCarrier ArithmeticEnvironmentScopeLookup.
Module ArithmeticRawReplacementTotalOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementTotalUse.ArithmeticRawReplacementTotalUse.
Definition export_source G P op xs (HM:derives G (conditions P))
 (HF:derives G (ArithmeticCheckerFacts.fact (source_table P) (Succ (source_bound P)) op xs)) :
 derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_cover G P) (source_model G P HM) (output_model G P HM) HF). Defined.
Definition export_completion G P op xs (HM:derives G (conditions P))
 (HF:derives G (ArithmeticCheckerFacts.fact (completion_table P) (Succ (completion_bound P)) op xs)) :
 derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (completion_cover G P HM) (completion_model G P HM) (output_model G P HM) HF). Defined.
Definition map_fact G P E F (HM:derives G (conditions P))
 (HF:derives G (ArithmeticIteratedEnvironmentSyntax.envshift (environments P) E F)) :
 derives G (ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (bound P)) ArithmeticRawReplacementProgram.Map [E;F]).
Proof.
 eapply ArithmeticSharedEnvironmentCarrier.map_to_raw;
 [exact (environment_cover G P)|exact (completion_cover G P HM)|exact (completion_model G P HM)|exact (output_model G P HM)|
 exact (ArithmeticIteratedEnvironmentSetup.target_model G _ (environment_conditions G P HM))|exact (raw_model G P HM)|exact HF].
Defined.
Definition lookup_raw G P E i v (HM:derives G (conditions P))
 (HF:derives G (ArithmeticHereditaryFacts.fact (lookup_table P) (Succ (lookup_bound P)) ArithmeticHereditaryProgram.EnvGet [E;i;v])) :
 derives G (ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (bound P)) ArithmeticRawReplacementProgram.Get [E;i;v]).
Proof.
 eapply ArithmeticSharedEnvironmentCarrier.get_to_raw;
 [exact (lookup_cover G P)|exact (completion_cover G P HM)|exact (completion_model G P HM)|exact (output_model G P HM)|
 exact (lookup_model G P HM)|exact (raw_model G P HM)|exact HF].
Defined.
Definition lookup_scope G P L n k i v (HM:derives G (conditions P))
 (HS:derives G (lifted_scoped P n k L))
 (HL:derives G (ArithmeticHereditaryFacts.fact (lookup_table P) (Succ (lookup_bound P)) ArithmeticHereditaryProgram.EnvGet [L;i;v])) :
 derives G (scoped P n v).
Proof.
 assert (SC:derives G (ArithmeticHereditaryFacts.fact (lookup_table P) (Succ (lookup_bound P)) ArithmeticHereditaryProgram.EnvScope [n;k;L])).
 { eapply ArithmeticHereditaryCarrier.two_model_fact;
 [exact (lookup_environment_cover G P)|apply reflexive|exact (completion_model G P HM)|exact (completion_model G P HM)|
 exact (ArithmeticIteratedEnvironmentSetup.target_model G _ (environment_conditions G P HM))|exact (lookup_model G P HM)|exact HS]. }
 eapply export_completion;[exact HM|].
 eapply and_right;exact (ArithmeticEnvironmentScopeLookup.lookup_scoped G (lookup_bound P) (completion_table P) (Succ (completion_bound P)) (lookup_table P) L n k i v (lookup_model G P HM) SC HL).
Defined.
Definition output_envelope G P m t v (HT:derives G (source P m t)) (HV:derives G (envelope (power P m t) v)) :
 derives G (envelope (ArithmeticRawReplacementTotalBounds.exponent (environment_bound P) (source_bound P) (source_bound P)) v).
Proof. eapply enlarge;[|exact HV].
 exact (ArithmeticRawSubstitutionBounds.monotone G (environment_bound P) m t (source_bound P) (source_bound P)
 (source_field G P m t 0 HT) (source_field G P m t 1 HT)). Defined.
Definition head_bound G P m n L t v (HT:derives G (source P m t))
 (HL:derives G (lifted_scoped P n m L)) (HV:derives G (envelope (power P m t) v)) :
 derives G (Le (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Replace [n;L;t;v]) (bound P)).
Proof.
 eapply transitive;[|exact (replacement_cover G P)].
 apply ArithmeticRawReplacementTotalBounds.raw_head;
 [exact (lifted_field G P n m L 0 HL)|exact (lifted_field G P n m L 2 HL)|exact (source_field G P m t 1 HT)|exact (output_envelope G P m t v HT HV)].
Defined.
Definition scope_bound G P m n t v (HT:derives G (source P m t)) (HN:derives G (Le n (environment_bound P)))
 (HV:derives G (envelope (power P m t) v)) : derives G (Le (invoke Scope [n;v]) (bound P)).
Proof.
 eapply transitive;[|exact (replacement_cover G P)].
 apply ArithmeticRawReplacementTotalBounds.scope_head;[exact HN|exact (output_envelope G P m t v HT HV)].
Defined.

End ArithmeticRawReplacementTotalOperations.
