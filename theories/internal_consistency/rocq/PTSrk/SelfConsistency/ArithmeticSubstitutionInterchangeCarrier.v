(** The original facts supply every induction and output bound. Compact-link scope is derived by original substitution preservation, giving literal Code guards in the fixed final model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionStatic ArithmeticScopeCarrier ArithmeticSubstitutionTransportCarrier ArithmeticModelCarrier ArithmeticSubstitutionScope ArithmeticSerializationBounds ArithmeticScopeSerialization.
Module ArithmeticSubstitutionInterchangeCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeSetup.ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax.ArithmeticSubstitutionInterchangeSyntax.
Definition source_to_input G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (input_bound P)).
Proof. exact (ArithmeticScopeCarrier.carrier_bound G _ _ (input_capacity G P HM)). Defined.
Definition input_to_compact G P (HM:derives G (conditions P)) : derives G (Le (input_bound P) (compact_bound P)).
Proof. exact (ArithmeticRawSubstitutionStatic.source_to_target G (compact_setup P) (compact_static G P HM)). Defined.
Definition compact_to_scope G P (HM:derives G (conditions P)) : derives G (Le (compact_bound P) (lift_scope_bound P)).
Proof. exact (ArithmeticScopeCarrier.carrier_bound G _ _ (lift_scope_capacity G P HM)). Defined.
Definition scope_to_lift G P (HM:derives G (conditions P)) : derives G (Le (lift_scope_bound P) (lift_bound P)).
Proof. eapply transitive;[apply ArithmeticShiftEnvelopes.carrier_bound|exact (lift_capacity G P HM)]. Defined.
Definition lift_to_output G P (HM:derives G (conditions P)) : derives G (Le (lift_bound P) (output_bound P)).
Proof. exact (ArithmeticSubstitutionTransportCarrier.target_capacity G _ _ (output_capacity G P HM)). Defined.
Definition source_to_compact G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (compact_bound P)).
Proof. eapply transitive;[exact (source_to_input G P HM)|exact (input_to_compact G P HM)]. Defined.
Definition input_to_scope G P (HM:derives G (conditions P)) : derives G (Le (input_bound P) (lift_scope_bound P)).
Proof. eapply transitive;[exact (input_to_compact G P HM)|exact (compact_to_scope G P HM)]. Defined.
Definition compact_to_lift G P (HM:derives G (conditions P)) : derives G (Le (compact_bound P) (lift_bound P)).
Proof. eapply transitive;[exact (compact_to_scope G P HM)|exact (scope_to_lift G P HM)]. Defined.
Definition source_to_lift G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (lift_bound P)).
Proof. eapply transitive;[exact (source_to_compact G P HM)|exact (compact_to_lift G P HM)]. Defined.
Definition source_to_output G P (HM:derives G (conditions P)) : derives G (Le (source_bound P) (output_bound P)).
Proof. eapply transitive;[exact (source_to_lift G P HM)|exact (lift_to_output G P HM)]. Defined.
Definition source_fact G P op xs (HM:derives G (conditions P)) (HF:derives G (fact (source_table P) (Succ (source_bound P)) op xs)) : derives G (fact (output_table P) (Succ (output_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_to_output G P HM) (source_model G P HM) (output_model G P HM) HF). Defined.
Definition scope_context G P n t (HS:derives G (scope P n t)) : derives G (Le (Succ (Succ n)) (source_bound P)).
Proof. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Scope [Succ (Succ n);t] 0 HS). Defined.
Definition compact_scope G P n k v u w (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HU:derives G (scoped P (Succ n) u)) (HV:derives G (scoped P n v)) (HF:derives G (link P k v u w)) : derives G (fact (lift_scope_table P) (Succ (lift_scope_bound P)) Scope [n;w]).
Proof.
 eapply ArithmeticSubstitutionScope.scope_substitute;[exact (lift_scope_capacity G P HM)|exact (compact_model G P HM)|exact (lift_scope_model G P HM)|exact HK| | |exact HF].
 - exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Scope [Succ n;u] (input_to_compact G P HM) (input_model G P HM) (compact_model G P HM) HU).
 - exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Scope [n;v] (input_to_scope G P HM) (input_model G P HM) (lift_scope_model G P HM) HV). Defined.
Definition compact_code G P n k v u w (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HU:derives G (scoped P (Succ n) u)) (HV:derives G (scoped P n v)) (HF:derives G (link P k v u w)) : derives G (fact (output_table P) (Succ (output_bound P)) Code [w]).
Proof.
 eapply ArithmeticScopeSerialization.scope_code;[exact (lift_scope_model G P HM)|exact (output_model G P HM)| |exact (compact_scope G P n k v u w HM HK HU HV HF)].
 eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone;exact (scope_to_lift G P HM)|exact (ArithmeticSubstitutionTransportCarrier.serialization_capacity G _ _ (output_capacity G P HM))]. Defined.
Definition head_bound G P j k v sv u t s x h w (HM:derives G (conditions P))
 (Hfirst:derives G (source P j u t s)) (HX:derives G (source P k v s x)) (HH:derives G (source P (Succ k) sv t h)) (HW:derives G (link P k v u w)) : derives G (Le (invoke Substitute [j;w;h;x]) (output_bound P)).
Proof.
 eapply ArithmeticSubstitutionTransportCarrier.target_head;[exact (output_capacity G P HM)| | | |].
 - eapply transitive;[apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Substitute [j;u;t;s] 0 Hfirst)|exact (source_to_lift G P HM)].
 - eapply transitive;[apply reflects;exact (field_bound G (compact_table P) (Succ (compact_bound P)) Substitute [k;v;u;w] 3 HW)|exact (compact_to_lift G P HM)].
 - eapply transitive;[apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Substitute [Succ k;sv;t;h] 3 HH)|exact (source_to_lift G P HM)].
 - eapply transitive;[apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Substitute [k;v;s;x] 3 HX)|exact (source_to_lift G P HM)]. Defined.
Definition use_at G P t n j k u v sv s x h w (HM:derives G (conditions P)) (HP:derives G (at_code P t))
 (HJ:derives G (Le j k)) (HK:derives G (Le k n)) (HS:derives G (scope P n t)) (HU:derives G (scoped P (Succ n) u)) (HV:derives G (scoped P n v)) (HVshift:derives G (scoped P (Succ n) sv))
 (Hfirst:derives G (source P j u t s)) (HX:derives G (source P k v s x)) (HR:derives G (shifted P j v sv)) (HH:derives G (source P (Succ k) sv t h)) (HW:derives G (link P k v u w)) : derives G (output P j w h x).
Proof.
 pose (f:=fun z=>match z with 0=>w|1=>h|2=>x|3=>s|4=>sv|5=>v|6=>u|7=>k|8=>j|_=>n end).
 assert (HB:forall z,z<10->derives G (Le (f z) (lift_bound P))).
 { intros [|[|[|[|[|[|[|[|[|[|z]]]]]]]]]] Hz;try lia;unfold f.
 - eapply transitive;[apply reflects;exact (field_bound G (compact_table P) (Succ (compact_bound P)) Substitute [k;v;u;w] 3 HW)|exact (compact_to_lift G P HM)].
 - eapply transitive;[apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Substitute [Succ k;sv;t;h] 3 HH)|exact (source_to_lift G P HM)].
 - eapply transitive;[apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Substitute [k;v;s;x] 3 HX)|exact (source_to_lift G P HM)].
 - eapply transitive;[apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Substitute [j;u;t;s] 3 Hfirst)|exact (source_to_lift G P HM)].
 - apply reflects;exact (field_bound G (lift_table P) (Succ (lift_bound P)) Shift [j;v;sv] 2 HR).
 - apply reflects;exact (field_bound G (lift_table P) (Succ (lift_bound P)) Shift [j;v;sv] 1 HR).
 - eapply transitive;[apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Substitute [j;u;t;s] 1 Hfirst)|exact (source_to_lift G P HM)].
 - eapply transitive;[apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Substitute [k;v;s;x] 0 HX)|exact (source_to_lift G P HM)].
 - apply reflects;exact (field_bound G (lift_table P) (Succ (lift_bound P)) Shift [j;v;sv] 0 HR).
 - eapply transitive;[do 2 apply forget_successor;exact (scope_context G P n t HS)|exact (source_to_lift G P HM)]. }
 pose proof (assigned 10 G (lift_bound P) _ f HB HP) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HJ) HK) HS) HU) HV) HVshift) Hfirst) HX) HR) HH) HW). Defined.

End ArithmeticSubstitutionInterchangeCarrier.
