(** Internal EA interchange for the ORIGINAL Substitute relation. Course-of-values induction discharges every recursive premise. The root form derives the extra shifted scope from its original Shift; finite model certificates and capacities remain explicit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax ArithmeticSubstitutionInterchangeCarrier ArithmeticSubstitutionInterchangeNodeLinks ArithmeticSubstitutionNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionConstructors ArithmeticSubstitutionTransportLeaves ArithmeticScopeViews ArithmeticScopeWeakeningSteps ArithmeticShiftNodeSquare ArithmeticRawSubstitutionStatic ArithmeticRawSubstitutionCompaction ArithmeticSubstitutionInterchangeLeafSteps ArithmeticSubstitutionInterchangeNodeSteps ArithmeticSubstitutionInterchangeOperations ArithmeticSubstitutionInterchangeLinks ArithmeticSubstitutionVariableCases ArithmeticHornCases ArithmeticModelCarrier.
Module ArithmeticSubstitutionInterchange.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeSetup.ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax.ArithmeticSubstitutionInterchangeSyntax ArithmeticSubstitutionInterchangeCarrier.ArithmeticSubstitutionInterchangeCarrier ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHornCases.ArithmeticHornCases.
Definition point_step G P t n j k u v sv s x h w (HM:derives G (conditions P))
 (HP:derives G (before (property P) t)) (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (HS:derives G (scope P n t))
 (HU:derives G (scoped P (Succ n) u))
 (HV:derives G (scoped P n v))
 (Hsv:derives G (scoped P (Succ n) sv))
 (Hfirst:derives G (source P j u t s))
 (Hsecond:derives G (source P k v s x))
 (HR:derives G (shifted P j v sv))
 (Hthird:derives G (source P (Succ k) sv t h))
 (HW:derives G (link P k v u w)) : derives G (output P j w h x).
Proof.
 pose proof (source_model G P HM) as MR.
 pose proof (output_model G P HM) as MT.
 pose proof (source_to_output G P HM) as C.
 pose proof (compact_code G P n k v u w HM HK HU HV HW) as HD.
 pose proof (head_bound G P j k v sv u t s x h w HM Hfirst Hsecond Hthird HW) as Hbound.
 pose proof (source_fact G P Substitute [j;u;t;s] HM Hfirst) as HF.
 pose proof (source_fact G P Substitute [k;v;s;x] HM Hsecond) as HXfact.
 pose proof (source_fact G P Substitute [Succ k;sv;t;h] HM Hthird) as HH.
 pose proof (ArithmeticModelCarrier.original_fact G _ _ _ _ Substitute [k;v;u;w]
 (transitive G _ _ _ (compact_to_lift G P HM) (lift_to_output G P HM)) (compact_model G P HM) MT HW) as Hlink.
 pose proof (ArithmeticSubstitutionInterchangeOperations.cancel G P n j k u v sv w HM HJ HK HU HV Hsv HW HR) as Hcancel.
 eapply checker;[|exact MR|eapply and_left;exact Hfirst|eapply and_right;exact Hfirst].
 change (branches [subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application]
 G (source_bound P) (source_table P) (Succ (source_bound P)) (invoke Substitute [j;u;t;s]) (output P j w h x)).
 split;[exact (ArithmeticSubstitutionInterchangeLeafSteps.sort_step G (source_bound P) (source_table P) (output_bound P) (output_table P) j k u v sv w t s x h MR MT C HJ HD HF HXfact HH Hlink Hcancel Hbound)|].
 split;[exact (ArithmeticSubstitutionInterchangeLeafSteps.variable_step G ArithmeticSubstitutionVariableCases.Below (source_bound P) (source_table P) (output_bound P) (output_table P) j k u v sv w t s x h MR MT C HJ HD HF HXfact HH Hlink Hcancel Hbound)|].
 split;[exact (ArithmeticSubstitutionInterchangeLeafSteps.variable_step G ArithmeticSubstitutionVariableCases.Selected (source_bound P) (source_table P) (output_bound P) (output_table P) j k u v sv w t s x h MR MT C HJ HD HF HXfact HH Hlink Hcancel Hbound)|].
 split;[exact (ArithmeticSubstitutionInterchangeLeafSteps.variable_step G ArithmeticSubstitutionVariableCases.Above (source_bound P) (source_table P) (output_bound P) (output_table P) j k u v sv w t s x h MR MT C HJ HD HF HXfact HH Hlink Hcancel Hbound)|].
 split;[exact (ArithmeticSubstitutionInterchangeNodeSteps.node_step G P PiNode n j k u v sv w t s x h HM HP HJ HK HS HU HV Hsv HR HW Hbound Hfirst Hsecond Hthird)|].
 split;[exact (ArithmeticSubstitutionInterchangeNodeSteps.node_step G P LamNode n j k u v sv w t s x h HM HP HJ HK HS HU HV Hsv HR HW Hbound Hfirst Hsecond Hthird)|].
 split;[exact (ArithmeticSubstitutionInterchangeNodeSteps.node_step G P AppNode n j k u v sv w t s x h HM HP HJ HK HS HU HV Hsv HR HW Hbound Hfirst Hsecond Hthird)|exact tt]. Defined.
Definition at_step G P t (HM:derives G (conditions P)) (HP:derives G (before (property P) t)) : derives G (at_code P t).
Proof.
 pose proof (push 10 (lift_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 10 (lift_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 11 apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
Definition all_interchange G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end;apply here. Defined.
Definition interchange G P n j k u v sv t s x h w (HM:derives G (conditions P)) (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (HS:derives G (scope P n t))
 (HU:derives G (scoped P (Succ n) u))
 (HV:derives G (scoped P n v))
 (Hsv:derives G (scoped P (Succ n) sv))
 (Hfirst:derives G (source P j u t s))
 (Hsecond:derives G (source P k v s x))
 (HR:derives G (shifted P j v sv))
 (Hthird:derives G (source P (Succ k) sv t h))
 (HW:derives G (link P k v u w)) : derives G (output P j w h x).
Proof.
 pose proof (all_elim G _ t (all_interchange G P HM)) as HP;rewrite property_inst in HP.
 exact (use_at G P t n j k u v sv s x h w HM HP HJ HK HS HU HV Hsv Hfirst Hsecond HR Hthird HW). Defined.
Definition original_interchange G P n j k u v sv t s x h w (HM:derives G (conditions P)) (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (HS:derives G (scope P n t))
 (HU:derives G (scoped P (Succ n) u))
 (HV:derives G (scoped P n v))
 (Hfirst:derives G (source P j u t s))
 (Hsecond:derives G (source P k v s x))
 (HR:derives G (fact (source_table P) (Succ (source_bound P)) Shift [j;v;sv]))
 (Hthird:derives G (source P (Succ k) sv t h))
 (HW:derives G (link P k v u w)) : derives G (output P j w h x).
Proof.
 eapply interchange;[exact HM|exact HJ|exact HK|exact HS|exact HU|exact HV| |exact Hfirst|exact Hsecond| |exact Hthird|exact HW].
 - eapply ArithmeticSubstitutionInterchangeOperations.original_scope;[exact HM|apply forget_successor;exact (scope_context G P n t HS)|exact HV|exact HR].
 - exact (ArithmeticSubstitutionInterchangeLinks.lift_original_shift G P j v sv HM HR). Defined.
Definition source_interchange G P n j k u v sv t s x h w (HM:derives G (conditions P))
 (HJ:derives G (Le j k)) (HK:derives G (Le k n)) (HS:derives G (scope P n t))
 (HU:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;u]))
 (HV:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;v]))
 (Hfirst:derives G (source P j u t s)) (Hsecond:derives G (source P k v s x))
 (HR:derives G (fact (source_table P) (Succ (source_bound P)) Shift [j;v;sv]))
 (Hthird:derives G (source P (Succ k) sv t h)) (HW:derives G (source P k v u w)) : derives G (output P j w h x).
Proof.
 pose proof (ArithmeticModelCarrier.original_fact G _ _ _ _ Scope [Succ n;u] (source_to_input G P HM) (source_model G P HM) (input_model G P HM) HU) as SU.
 pose proof (ArithmeticModelCarrier.original_fact G _ _ _ _ Scope [n;v] (source_to_input G P HM) (source_model G P HM) (input_model G P HM) HV) as SV.
 pose proof (ArithmeticRawSubstitutionCompaction.compact G (ArithmeticRawSubstitutionStatic.specialize (compact_setup P) n v) (source_bound P) (source_table P) k u w
 (ArithmeticRawSubstitutionStatic.ready G (compact_setup P) n v (compact_static G P HM) SV) (source_model G P HM) HK SU HW) as Hcompact.
 eapply original_interchange;[exact HM|exact HJ|exact HK|exact HS|exact SU|exact SV|exact Hfirst|exact Hsecond|exact HR|exact Hthird|eapply and_right;exact Hcompact]. Defined.
Definition universal P : derives [] (Imp (conditions P) (All (property P))).
Proof. apply imp_intro,all_interchange,here. Defined.

End ArithmeticSubstitutionInterchange.
