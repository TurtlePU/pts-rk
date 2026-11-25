(** Reuse actual model inclusion, raw/shared environment agreement and original Shift scope. Source scope bounds remain explicit numeric conditions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalUse ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityOperations ArithmeticRawReplacementRenamingBase ArithmeticRawReplacementProgram ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticModelCarrier ArithmeticShiftScope ArithmeticStructuralCallBounds ArithmeticEnvironmentAlignmentSetup ArithmeticEnvironmentMapSeed.
Module ArithmeticRawInterchangeOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax.
Definition syntax_model G P (HM:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (bound P) (syntax_table P) (Succ (bound P))).
Proof. exact (ArithmeticRawReplacementTotalSetup.output_model G _ (total_conditions G P HM)). Defined.
Definition raw_model G P (HM:derives G (conditions P)) : derives G (ArithmeticRawReplacementProgram.model (bound P) (syntax_table P) (Succ (bound P)) (raw_table P) (Succ (bound P))).
Proof. exact (ArithmeticRawReplacementTotalSetup.raw_model G _ (total_conditions G P HM)). Defined.
Definition worker_model G P (HM:derives G (conditions P)) : derives G (ArithmeticHereditaryFacts.model (bound P) (syntax_table P) (Succ (bound P)) (worker_table P) (Succ (bound P))).
Proof. exact (ArithmeticHereditaryNaturalitySetup.worker_model G _ (naturality_conditions G P HM)). Defined.
Definition completion_model G P (HM:derives G (conditions P)) : derives G (ArithmeticCheckerFacts.model (completion_bound P) (completion_table P) (Succ (completion_bound P))).
Proof. exact (ArithmeticHereditaryNaturalitySetup.completion_model G _ (naturality_conditions G P HM)). Defined.
Definition input_raw_cover G P (HM:derives G (conditions P)) : derives G (Le (input_bound P) (bound P)).
Proof. eapply transitive;[exact (input_cover G P HM)|exact (ArithmeticRawReplacementTotalSetup.source_cover G (total P))]. Defined.
Definition input_source G P op xs (HM:derives G (conditions P)) (HF:derives G (input P op xs)) :
 derives G (ArithmeticCheckerFacts.fact (ArithmeticRawReplacementTotalSetup.source_table (total P)) (Succ (ArithmeticRawReplacementTotalSetup.source_bound (total P))) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (input_cover G P HM) (input_model G P HM) (ArithmeticRawReplacementTotalSetup.source_model G _ (total_conditions G P HM)) HF). Defined.
Definition input_syntax G P op xs (HM:derives G (conditions P)) (HF:derives G (input P op xs)) : derives G (syntax P op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (input_raw_cover G P HM) (input_model G P HM) (syntax_model G P HM) HF). Defined.
Definition export G P op xs (HM:derives G (conditions P)) (HF:derives G (syntax P op xs)) : derives G (target P op xs).
Proof. exact (ArithmeticHereditaryNaturalityOperations.export G (naturality P) op xs (naturality_conditions G P HM) HF). Defined.
Definition input_target G P op xs (HM:derives G (conditions P)) (HF:derives G (input P op xs)) : derives G (target P op xs).
Proof. eapply export;[exact HM|eapply input_syntax;[exact HM|exact HF]]. Defined.
Definition raw_field G P op xs j (HF:derives G (raw P op xs)) : derives G (Le (nth j xs Zero) (bound P)).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound G (raw_table P) (Succ (bound P)) (ArithmeticRawReplacementProgram.slot op) xs j HF). Defined.
Definition old_field G P op xs j (HF:derives G (old P op xs)) : derives G (Le (nth j xs Zero) (bound P)).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound G (worker_table P) (Succ (bound P)) (ArithmeticHereditaryProgram.slot op) xs j HF). Defined.
Definition input_field G P op xs j (HF:derives G (input P op xs)) : derives G (Le (nth j xs Zero) (input_bound P)).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound G (input_table P) (Succ (input_bound P)) op xs j HF). Defined.
Definition target_field G P op xs j (HF:derives G (target P op xs)) : derives G (Le (nth j xs Zero) (completion_bound P)).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound G (completion_table P) (Succ (completion_bound P)) op xs j HF). Defined.
Definition syntax_field G P op xs j (HF:derives G (syntax P op xs)) : derives G (Le (nth j xs Zero) (bound P)).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound G (syntax_table P) (Succ (bound P)) op xs j HF). Defined.
Definition env_field G P n k E j (HF:derives G (env_scoped P n k E)) :
 derives G (Le (nth j [n;k;E] Zero) (ArithmeticRawReplacementTotalSetup.environment_bound (total P))).
Proof. exact (ArithmeticRawReplacementTotalUse.lifted_field G (total P) n k E j HF). Defined.
Definition env_raw_field G P n k E j (HF:derives G (env_scoped P n k E)) : derives G (Le (nth j [n;k;E] Zero) (bound P)).
Proof. eapply transitive;[exact (env_field G P n k E j HF)|exact (ArithmeticRawReplacementTotalSetup.environment_cover G (total P))]. Defined.
Definition get_fact G P E i v (HM:derives G (conditions P))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Get [E;i;v])) :
 derives G (old P ArithmeticHereditaryProgram.EnvGet [E;i;v]).
Proof. exact (ArithmeticRawReplacementRenamingBase.get_fact G (naturality P) (raw_table P) E i v (naturality_conditions G P HM) (raw_model G P HM) HF). Defined.
Definition map_fact G P E F (HM:derives G (conditions P))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;F])) :
 derives G (old P ArithmeticHereditaryProgram.EnvShift [E;F]).
Proof. exact (ArithmeticRawReplacementRenamingBase.map_fact G (naturality P) (raw_table P) E F (naturality_conditions G P HM) (raw_model G P HM) HF). Defined.
Definition variable_lookup G P n E a i v (HM:derives G (conditions P))
 (HN:derives G (target P Natural [a;i]))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;unary TVar a;v])) :
 derives G (old P ArithmeticHereditaryProgram.EnvGet [E;i;v]).
Proof. exact (ArithmeticRawReplacementRenamingBase.variable_lookup G (naturality P) (raw_table P) n E a i v (naturality_conditions G P HM) (raw_model G P HM) HN HF). Defined.
Definition scope_shift G P m u v (HM:derives G (conditions P))
 (HS:derives G (source P m u)) (HF:derives G (input P Shift [Zero;u;v]))
 (HN:derives G (Le (Succ m) (input_bound P))) : derives G (source P (Succ m) v).
Proof.
 eapply ArithmeticShiftScope.scope_shift;
 [exact (ArithmeticRawReplacementTotalSetup.source_model G _ (total_conditions G P HM))|exact HS|exact (input_source G P Shift [Zero;u;v] HM HF)|].
 eapply transitive;[|exact (scope_cover G P HM)].
 unfold invoke;cbn [tuple_term].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HN|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact (input_field G P Shift [Zero;u;v] 2 HF)|apply reflexive].
Defined.
Definition map_zero G P E F (HM:derives G (conditions P))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;F]))
 (HB:derives G (Le (lifted F) (bound P))) : derives G (aligned P Zero E (lifted F)).
Proof.
 eapply ArithmeticEnvironmentAlignmentSetup.base;
 [exact (ArithmeticHereditaryNaturalitySetup.alignment_conditions G _ (naturality_conditions G P HM))|apply ArithmeticOrderDeductions.zero|exact (raw_field G P ArithmeticRawReplacementProgram.Map [E;F] 0 HF)|exact HB|].
 eapply ArithmeticEnvironmentMapSeed.from_shift;
 [exact (ArithmeticHereditaryNaturalitySetup.map_conditions G _ (naturality_conditions G P HM))|exact (map_fact G P E F HM HF)].
Defined.

End ArithmeticRawInterchangeOperations.
