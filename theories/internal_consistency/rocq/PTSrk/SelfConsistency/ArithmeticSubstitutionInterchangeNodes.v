(** Eliminate all three original bounded substitution node views and construct their interchange. Bound witnesses are read from the actual accepted source facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax ArithmeticSubstitutionInterchangeCarrier ArithmeticSubstitutionInterchangeNodeLinks ArithmeticSubstitutionNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionConstructors ArithmeticSubstitutionTransportLeaves ArithmeticScopeViews ArithmeticScopeWeakeningSteps ArithmeticShiftNodeSquare ArithmeticSubstitutionInterchangeNodeValues.
Module ArithmeticSubstitutionInterchangeNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeSetup.ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax.ArithmeticSubstitutionInterchangeSyntax ArithmeticSubstitutionInterchangeCarrier.ArithmeticSubstitutionInterchangeCarrier ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition with_input G P q n j k u v sv w a b s x h c d ub e f vb (HM:derives G (conditions P))
 (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (HS:derives G (scope P n (binary (tag q) a b)))
 (HU:derives G (scoped P (Succ n) u))
 (HV:derives G (scoped P n v))
 (Hsv:derives G (scoped P (Succ n) sv))
 (HR:derives G (shifted P j v sv))
 (HW:derives G (link P k v u w))
 (HA:derives G (at_code P a))
 (HB:derives G (at_code P b))
 (Hbound:derives G (Le (invoke Substitute [j;w;h;x]) (output_bound P)))
 (SP:derives G (ArithmeticSubstitutionNodeView.point q (source_table P) (Succ (source_bound P)) j u a b s c d ub))
 (XP:derives G (ArithmeticSubstitutionNodeView.point q (source_table P) (Succ (source_bound P)) k v c d x e f vb))
 (Hthird:derives G (source P (Succ k) sv (binary (tag q) a b) h)) : derives G (output P j w h x).
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view G q (source_bound P) (source_table P) (Succ k) sv a b h (source_model G P HM) Hthird) as Hview.
 pose proof (push 3 (source_bound P) G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 3 (source_bound P) G _ HJ) as PHJ;unfold raise in PHJ;cbn [rename_formula] in PHJ;cbn [rename_term map] in PHJ.
 pose proof (push 3 (source_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (push 3 (source_bound P) G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula] in PHS;rewrite scope_rename,binary_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (push 3 (source_bound P) G _ HU) as PHU;unfold raise in PHU;cbn [rename_formula] in PHU;rewrite scoped_rename in PHU;cbn [rename_term map] in PHU.
 pose proof (push 3 (source_bound P) G _ HV) as PHV;unfold raise in PHV;cbn [rename_formula] in PHV;rewrite scoped_rename in PHV;cbn [rename_term map] in PHV.
 pose proof (push 3 (source_bound P) G _ Hsv) as PHsv;unfold raise in PHsv;cbn [rename_formula] in PHsv;rewrite scoped_rename in PHsv;cbn [rename_term map] in PHsv.
 pose proof (push 3 (source_bound P) G _ HR) as PHR;unfold raise in PHR;cbn [rename_formula] in PHR;rewrite shifted_rename in PHR;cbn [rename_term map] in PHR.
 pose proof (push 3 (source_bound P) G _ HW) as PHW;unfold raise in PHW;cbn [rename_formula] in PHW;rewrite link_rename in PHW;cbn [rename_term map] in PHW.
 pose proof (push 3 (source_bound P) G _ HA) as PHA;unfold raise in PHA;cbn [rename_formula] in PHA;rewrite at_rename in PHA;cbn [rename_term map] in PHA.
 pose proof (push 3 (source_bound P) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite at_rename in PHB;cbn [rename_term map] in PHB.
 pose proof (push 3 (source_bound P) G _ Hbound) as PHbound;unfold raise in PHbound;cbn [rename_formula] in PHbound;rewrite invoke_rename in PHbound;cbn [rename_term map] in PHbound.
 pose proof (push 3 (source_bound P) G _ SP) as PSP;unfold raise in PSP;cbn [rename_formula] in PSP;rewrite ArithmeticSubstitutionNodeView.point_rename in PSP;cbn [rename_term map] in PSP.
 pose proof (push 3 (source_bound P) G _ XP) as PXP;unfold raise in PXP;cbn [rename_formula] in PXP;rewrite ArithmeticSubstitutionNodeView.point_rename in PXP;cbn [rename_term map] in PXP.
 unfold ArithmeticSubstitutionNodeView.result in Hview;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hview].
 unfold raise;rewrite output_rename.
 eapply ArithmeticSubstitutionInterchangeNodeValues.with_views;[relax PHM|relax PHJ|relax PHK|relax PHS|relax PHU|relax PHV|relax PHsv|relax PHR|relax PHW|relax PHA|relax PHB|relax PHbound|relax PSP|relax PXP|apply here]. Defined.
Definition with_output G P q n j k u v sv w a b s x h c d ub (HM:derives G (conditions P))
 (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (HS:derives G (scope P n (binary (tag q) a b)))
 (HU:derives G (scoped P (Succ n) u))
 (HV:derives G (scoped P n v))
 (Hsv:derives G (scoped P (Succ n) sv))
 (HR:derives G (shifted P j v sv))
 (HW:derives G (link P k v u w))
 (HA:derives G (at_code P a))
 (HB:derives G (at_code P b))
 (Hbound:derives G (Le (invoke Substitute [j;w;h;x]) (output_bound P)))
 (SP:derives G (ArithmeticSubstitutionNodeView.point q (source_table P) (Succ (source_bound P)) j u a b s c d ub))
 (Hsecond:derives G (source P k v s x))
 (Hthird:derives G (source P (Succ k) sv (binary (tag q) a b) h)) : derives G (output P j w h x).
Proof.
 assert (HF:derives G (source P k v (binary (tag q) c d) x)).
 { eapply transport;[|exact Hsecond]. split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;exact SP|split;[apply eq_reflexivity|exact tt]]]]. }
 pose proof (ArithmeticSubstitutionNodeView.node_view G q (source_bound P) (source_table P) k v c d x (source_model G P HM) HF) as Hview.
 pose proof (push 3 (source_bound P) G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 3 (source_bound P) G _ HJ) as PHJ;unfold raise in PHJ;cbn [rename_formula] in PHJ;cbn [rename_term map] in PHJ.
 pose proof (push 3 (source_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (push 3 (source_bound P) G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula] in PHS;rewrite scope_rename,binary_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (push 3 (source_bound P) G _ HU) as PHU;unfold raise in PHU;cbn [rename_formula] in PHU;rewrite scoped_rename in PHU;cbn [rename_term map] in PHU.
 pose proof (push 3 (source_bound P) G _ HV) as PHV;unfold raise in PHV;cbn [rename_formula] in PHV;rewrite scoped_rename in PHV;cbn [rename_term map] in PHV.
 pose proof (push 3 (source_bound P) G _ Hsv) as PHsv;unfold raise in PHsv;cbn [rename_formula] in PHsv;rewrite scoped_rename in PHsv;cbn [rename_term map] in PHsv.
 pose proof (push 3 (source_bound P) G _ HR) as PHR;unfold raise in PHR;cbn [rename_formula] in PHR;rewrite shifted_rename in PHR;cbn [rename_term map] in PHR.
 pose proof (push 3 (source_bound P) G _ HW) as PHW;unfold raise in PHW;cbn [rename_formula] in PHW;rewrite link_rename in PHW;cbn [rename_term map] in PHW.
 pose proof (push 3 (source_bound P) G _ HA) as PHA;unfold raise in PHA;cbn [rename_formula] in PHA;rewrite at_rename in PHA;cbn [rename_term map] in PHA.
 pose proof (push 3 (source_bound P) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite at_rename in PHB;cbn [rename_term map] in PHB.
 pose proof (push 3 (source_bound P) G _ Hbound) as PHbound;unfold raise in PHbound;cbn [rename_formula] in PHbound;rewrite invoke_rename in PHbound;cbn [rename_term map] in PHbound.
 pose proof (push 3 (source_bound P) G _ SP) as PSP;unfold raise in PSP;cbn [rename_formula] in PSP;rewrite ArithmeticSubstitutionNodeView.point_rename in PSP;cbn [rename_term map] in PSP.
 pose proof (push 3 (source_bound P) G _ Hthird) as PHthird;unfold raise in PHthird;cbn [rename_formula] in PHthird;rewrite source_rename,binary_rename in PHthird;cbn [rename_term map] in PHthird.
 unfold ArithmeticSubstitutionNodeView.result in Hview;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hview].
 unfold raise;rewrite output_rename.
 eapply with_input;[relax PHM|relax PHJ|relax PHK|relax PHS|relax PHU|relax PHV|relax PHsv|relax PHR|relax PHW|relax PHA|relax PHB|relax PHbound|relax PSP|apply here|relax PHthird]. Defined.
Definition node_complete G P q n j k u v sv w a b s x h (HM:derives G (conditions P))
 (HJ:derives G (Le j k))
 (HK:derives G (Le k n))
 (HS:derives G (scope P n (binary (tag q) a b)))
 (HU:derives G (scoped P (Succ n) u))
 (HV:derives G (scoped P n v))
 (Hsv:derives G (scoped P (Succ n) sv))
 (HR:derives G (shifted P j v sv))
 (HW:derives G (link P k v u w))
 (HA:derives G (at_code P a))
 (HB:derives G (at_code P b))
 (Hbound:derives G (Le (invoke Substitute [j;w;h;x]) (output_bound P)))
 (Hfirst:derives G (source P j u (binary (tag q) a b) s))
 (Hsecond:derives G (source P k v s x))
 (Hthird:derives G (source P (Succ k) sv (binary (tag q) a b) h)) : derives G (output P j w h x).
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view G q (source_bound P) (source_table P) j u a b s (source_model G P HM) Hfirst) as Hview.
 pose proof (push 3 (source_bound P) G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 3 (source_bound P) G _ HJ) as PHJ;unfold raise in PHJ;cbn [rename_formula] in PHJ;cbn [rename_term map] in PHJ.
 pose proof (push 3 (source_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (push 3 (source_bound P) G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula] in PHS;rewrite scope_rename,binary_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (push 3 (source_bound P) G _ HU) as PHU;unfold raise in PHU;cbn [rename_formula] in PHU;rewrite scoped_rename in PHU;cbn [rename_term map] in PHU.
 pose proof (push 3 (source_bound P) G _ HV) as PHV;unfold raise in PHV;cbn [rename_formula] in PHV;rewrite scoped_rename in PHV;cbn [rename_term map] in PHV.
 pose proof (push 3 (source_bound P) G _ Hsv) as PHsv;unfold raise in PHsv;cbn [rename_formula] in PHsv;rewrite scoped_rename in PHsv;cbn [rename_term map] in PHsv.
 pose proof (push 3 (source_bound P) G _ HR) as PHR;unfold raise in PHR;cbn [rename_formula] in PHR;rewrite shifted_rename in PHR;cbn [rename_term map] in PHR.
 pose proof (push 3 (source_bound P) G _ HW) as PHW;unfold raise in PHW;cbn [rename_formula] in PHW;rewrite link_rename in PHW;cbn [rename_term map] in PHW.
 pose proof (push 3 (source_bound P) G _ HA) as PHA;unfold raise in PHA;cbn [rename_formula] in PHA;rewrite at_rename in PHA;cbn [rename_term map] in PHA.
 pose proof (push 3 (source_bound P) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite at_rename in PHB;cbn [rename_term map] in PHB.
 pose proof (push 3 (source_bound P) G _ Hbound) as PHbound;unfold raise in PHbound;cbn [rename_formula] in PHbound;rewrite invoke_rename in PHbound;cbn [rename_term map] in PHbound.
 pose proof (push 3 (source_bound P) G _ Hsecond) as PHsecond;unfold raise in PHsecond;cbn [rename_formula] in PHsecond;rewrite source_rename in PHsecond;cbn [rename_term map] in PHsecond.
 pose proof (push 3 (source_bound P) G _ Hthird) as PHthird;unfold raise in PHthird;cbn [rename_formula] in PHthird;rewrite source_rename,binary_rename in PHthird;cbn [rename_term map] in PHthird.
 unfold ArithmeticSubstitutionNodeView.result in Hview;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hview].
 unfold raise;rewrite output_rename.
 eapply with_output;[relax PHM|relax PHJ|relax PHK|relax PHS|relax PHU|relax PHV|relax PHsv|relax PHR|relax PHW|relax PHA|relax PHB|relax PHbound|apply here|relax PHsecond|relax PHthird]. Defined.

End ArithmeticSubstitutionInterchangeNodes.
