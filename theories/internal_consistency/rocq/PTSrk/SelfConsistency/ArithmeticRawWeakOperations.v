(** Transport actual original and normalized facts to the fixed completion models; recover replacement scopes and instantiate the independently proved beta law. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawWeakSetup ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementProgram ArithmeticNormalizedProgram ArithmeticStructuralCallBounds ArithmeticRawWeakSyntax ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticRawReplacementScope ArithmeticRawBinderScope ArithmeticRawIteratedEnvironment ArithmeticRawInterchangePublicSyntax.
Module ArithmeticRawWeakOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRawWeakSetup.ArithmeticRawWeakSetup ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticRawWeakSyntax.ArithmeticRawWeakSyntax.
Definition input_raw_cover G P (HM:derives G (conditions P)) : derives G (Le (input_bound P) (bound P)).
Proof. eapply transitive;[exact (input_cover G P HM)|apply ArithmeticRawReplacementTotalSetup.source_cover]. Defined.
Definition raw_completion_cover G P : derives G (Le (bound P) (completion_bound P)).
Proof. apply extend_right. Defined.
Definition input_completion_cover G P (HM:derives G (conditions P)) : derives G (Le (input_bound P) (completion_bound P)).
Proof. eapply transitive;[exact (input_raw_cover G P HM)|apply raw_completion_cover]. Defined.
Definition syntax_model G P (HM:derives G (conditions P)) : derives G (model (bound P) (ArithmeticRawReplacementTotalSetup.syntax_table (total P)) (Succ (bound P))).
Proof. exact (ArithmeticRawReplacementTotalSetup.output_model G (total P) (total_conditions G P HM)). Defined.
Definition raw_model G P (HM:derives G (conditions P)) : derives G (ArithmeticRawReplacementProgram.model (bound P) (ArithmeticRawReplacementTotalSetup.syntax_table (total P)) (Succ (bound P)) (ArithmeticRawReplacementTotalSetup.raw_table (total P)) (Succ (bound P))).
Proof. exact (ArithmeticRawReplacementTotalSetup.raw_model G (total P) (total_conditions G P HM)). Defined.
Definition input_source G P op xs (HM:derives G (conditions P)) (HF:derives G (original P op xs)) :
 derives G (fact (ArithmeticRawReplacementTotalSetup.source_table (total P)) (Succ (ArithmeticRawReplacementTotalSetup.source_bound (total P))) op xs).
Proof. eapply ArithmeticModelCarrier.original_fact;[exact (input_cover G P HM)|exact (input_model G P HM)|exact (ArithmeticRawReplacementTotalSetup.source_model G (total P) (total_conditions G P HM))|exact HF]. Defined.
Definition export_scope G P n v (HM:derives G (conditions P)) (HF:derives G (ArithmeticRawReplacementTotalSyntax.scoped (total P) n v)) : derives G (target P Scope [n;v]).
Proof. eapply ArithmeticModelCarrier.original_fact;[apply raw_completion_cover|exact (syntax_model G P HM)|exact (completion_model G P HM)|exact HF]. Defined.
Definition auxiliary_fact G P op xs (HM:derives G (conditions P))
 (HF:derives G (fact (input_aux P) (Succ (input_bound P)) (slot op) xs)) : derives G (fact (output_aux P) (Succ (output_bound P)) (slot op) xs).
Proof.
 eapply ArithmeticRelativeModelCarrier.two_model_fact;
 [eapply transitive;[exact (input_raw_cover G P HM)|apply extend_right]|exact (input_completion_cover G P HM)|exact (input_model G P HM)|exact (completion_model G P HM)|exact (input_normalized G P HM)|exact (output_normalized G P HM)|exact HF].
Defined.
Definition replacement_scope G P n k E t v (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E)) (HS:derives G (scoped P k t)) (HF:derives G (replaced P n E t v)) : derives G (target P Scope [n;v]).
Proof.
 apply (export_scope G P n v HM);eapply ArithmeticRawReplacementScope.replacement_scope;
 [exact (total_conditions G P HM)|exact HE|exact (input_source G P Scope [k;t] HM HS)|exact HF]. Defined.
Definition body_scope G P n k E D t v (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E)) (HS:derives G (scoped P (Succ k) t))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;D]))
 (HJ:derives G (replaced P (Succ n) (ArithmeticRawIteratedEnvironment.lifted D) t v)) : derives G (target P Scope [Succ n;v]).
Proof.
 apply (export_scope G P (Succ n) v HM);eapply ArithmeticRawBinderScope.body_scope;
 [exact (total_conditions G P HM)|exact HE|exact (input_source G P Scope [Succ k;t] HM HS)|exact HF|exact HJ]. Defined.
Definition beta_substitution G P n k E D u t s x h w (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E)) (HU:derives G (scoped P k u))
 (HS:derives G (scoped P (Succ k) t)) (HI:derives G (original P Substitute [Zero;u;t;s]))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;D]))
 (HL:derives G (replaced P n E s x))
 (HJ:derives G (replaced P (Succ n) (ArithmeticRawIteratedEnvironment.lifted D) t h))
 (HW:derives G (replaced P n E u w)) : derives G (target P Substitute [Zero;w;h;x]).
Proof.
 exact (ArithmeticRawInterchangePublicSyntax.use_law G (total P) (input_bound P) (input_table P) (completion_table P) n k E D u t s x h w
 (beta_law G P HM) HE (input_source G P Scope [k;u] HM HU) HS HI HF HL HJ HW).
Defined.
Definition root_bound G P n k E t d s x y (HM:derives G (conditions P))
 (HS:derives G (source P k t d s)) (HX:derives G (replaced P n E t x)) (HY:derives G (replaced P n E s y)) : derives G (Le (query WeakTarget [n;x;d;y]) (output_bound P)).
Proof.
 eapply transitive;[|apply extend_left].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;[|apply reflexive]]]]].
 - exact (raw_field G P ArithmeticRawReplacementProgram.Replace [n;E;t;x] 0 HX).
 - exact (raw_field G P ArithmeticRawReplacementProgram.Replace [n;E;t;x] 3 HX).
 - eapply transitive;[exact (source_field G P k t d s 2 HS)|exact (input_raw_cover G P HM)].
 - exact (raw_field G P ArithmeticRawReplacementProgram.Replace [n;E;s;y] 3 HY).
Defined.

End ArithmeticRawWeakOperations.
