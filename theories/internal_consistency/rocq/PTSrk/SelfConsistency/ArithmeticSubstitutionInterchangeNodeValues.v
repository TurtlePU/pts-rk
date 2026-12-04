(** Construct original binary interchange from its three literal node views. Both annotated fields use the same bounded induction; the body uses newly constructed compact links and scope-preserving source links. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax ArithmeticSubstitutionInterchangeCarrier ArithmeticSubstitutionInterchangeNodeLinks ArithmeticSubstitutionNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionConstructors ArithmeticSubstitutionTransportLeaves ArithmeticScopeViews ArithmeticScopeWeakeningSteps ArithmeticShiftNodeSquare.
Module ArithmeticSubstitutionInterchangeNodeValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSubstitutionInterchangeSetup.ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeSyntax.ArithmeticSubstitutionInterchangeSyntax ArithmeticSubstitutionInterchangeCarrier.ArithmeticSubstitutionInterchangeCarrier ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition values_complete G P q n j k u v sv w a b s x h c d ub e f vb aa bb svb wb (HM:derives G (conditions P))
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
 (IP:derives G (ArithmeticSubstitutionNodeView.point q (source_table P) (Succ (source_bound P)) (Succ k) sv a b h aa bb svb))
 (HL:derives G (ArithmeticSubstitutionBinaryConstructors.link q (output_table P) (Succ (output_bound P)) w wb))
 (Hnew:derives G (link P (next q k) vb ub wb)) : derives G (output P j w h x).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ SP)) as HSlink.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ SP))) as HSa.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ SP))) as HSb.
 pose proof (and_left _ _ _ (and_right _ _ _ XP)) as HXlink.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ XP))) as HXa.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ XP))) as HXb.
 pose proof (and_left _ _ _ (and_right _ _ _ IP)) as HIlink.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ IP))) as HIa.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ IP))) as HIb.
 pose proof (ArithmeticScopeViews.node_children G q _ _ (Succ (Succ n)) a b (source_model G P HM) HS) as Hchildren.
 pose proof (scope_context G P n (binary (tag q) a b) HS) as HN.
 pose proof (ArithmeticSubstitutionInterchangeNodeLinks.child_scope G P q (Succ n) u ub HM HN HU HSlink) as HUb.
 pose proof (ArithmeticSubstitutionInterchangeNodeLinks.child_scope G P q n v vb HM (forget_successor G (Succ n) _ HN) HV HXlink) as HVb.
 pose proof (ArithmeticSubstitutionInterchangeNodeLinks.child_scope G P q (Succ n) sv svb HM HN Hsv HIlink) as HSVb.
 rewrite ArithmeticShiftNodeSquare.next_succ in HUb,HSVb,HIb.
 assert (HJbound:derives G (Le (Succ j) (source_bound P))).
 { eapply transitive;[apply successor_monotone;eapply transitive;[exact HJ|exact HK]|apply forget_successor;exact HN]. }
 pose proof (ArithmeticSubstitutionInterchangeNodeLinks.child_shift G P q j v sv vb svb HM HJbound HR HXlink HIlink) as HRb.
 eapply ArithmeticSubstitutionTransportLeaves.values_transport;[eapply and_left;exact IP|eapply and_left;exact XP|].
 eapply ArithmeticSubstitutionConstructors.node;[exact (output_model G P HM)|exact HL| | |].
 - eapply use_at;[exact HM|exact HA|exact HJ|exact HK|eapply and_left;exact Hchildren|exact HU|exact HV|exact Hsv|exact HSa|exact HXa|exact HR|exact HIa|exact HW].
 - eapply use_at;[exact HM|exact HB|apply ArithmeticScopeWeakeningSteps.next_monotone;exact HJ|apply ArithmeticScopeWeakeningSteps.next_monotone;exact HK| |exact HUb|exact HVb|exact HSVb|exact HSb|exact HXb|exact HRb|exact HIb|exact Hnew].
   destruct q;exact (and_right _ _ _ Hchildren).
 - exact (ArithmeticSubstitutionTransportLeaves.values_bound G (output_bound P) j w h x _ _ (and_left _ _ _ IP) (and_left _ _ _ XP) Hbound). Defined.
Definition with_views G P q n j k u v sv w a b s x h c d ub e f vb aa bb svb (HM:derives G (conditions P))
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
 (IP:derives G (ArithmeticSubstitutionNodeView.point q (source_table P) (Succ (source_bound P)) (Succ k) sv a b h aa bb svb)) : derives G (output P j w h x).
Proof.
 pose proof (ArithmeticSubstitutionInterchangeNodeLinks.construct G P q n k v u w ub vb HM HK (scope_context G P n (binary (tag q) a b) HS) HU HV HW (and_left _ _ _ (and_right _ _ _ SP)) (and_left _ _ _ (and_right _ _ _ XP))) as Hnext.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (renaming _ _ Datatypes.S HJ) as PHJ;cbn [rename_formula] in PHJ;cbn [rename_term map] in PHJ.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;cbn [rename_formula] in PHS;rewrite scope_rename,binary_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;cbn [rename_formula] in PHU;rewrite scoped_rename in PHU;cbn [rename_term map] in PHU.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;cbn [rename_formula] in PHV;rewrite scoped_rename in PHV;cbn [rename_term map] in PHV.
 pose proof (renaming _ _ Datatypes.S Hsv) as PHsv;cbn [rename_formula] in PHsv;rewrite scoped_rename in PHsv;cbn [rename_term map] in PHsv.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;cbn [rename_formula] in PHR;rewrite shifted_rename in PHR;cbn [rename_term map] in PHR.
 pose proof (renaming _ _ Datatypes.S HW) as PHW;cbn [rename_formula] in PHW;rewrite link_rename in PHW;cbn [rename_term map] in PHW.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;cbn [rename_formula] in PHA;rewrite at_rename in PHA;cbn [rename_term map] in PHA.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula] in PHB;rewrite at_rename in PHB;cbn [rename_term map] in PHB.
 pose proof (renaming _ _ Datatypes.S Hbound) as PHbound;cbn [rename_formula] in PHbound;rewrite invoke_rename in PHbound;cbn [rename_term map] in PHbound.
 pose proof (renaming _ _ Datatypes.S SP) as PSP;cbn [rename_formula] in PSP;rewrite ArithmeticSubstitutionNodeView.point_rename in PSP;cbn [rename_term map] in PSP.
 pose proof (renaming _ _ Datatypes.S XP) as PXP;cbn [rename_formula] in PXP;rewrite ArithmeticSubstitutionNodeView.point_rename in PXP;cbn [rename_term map] in PXP.
 pose proof (renaming _ _ Datatypes.S IP) as PIP;cbn [rename_formula] in PIP;rewrite ArithmeticSubstitutionNodeView.point_rename in PIP;cbn [rename_term map] in PIP.
 eapply ex_elim;[exact Hnext|]. unfold shift_formula;rewrite output_rename.
 eapply values_complete;[relax PHM|relax PHJ|relax PHK|relax PHS|relax PHU|relax PHV|relax PHsv|relax PHR|relax PHW|relax PHA|relax PHB|relax PHbound|relax PSP|relax PXP|relax PIP|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here]. Defined.

End ArithmeticSubstitutionInterchangeNodeValues.
