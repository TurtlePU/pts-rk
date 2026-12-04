(** Eliminate the actual application and annotated lambda substitution witnesses, retaining the original replacement shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakSubstitutionSetup ArithmeticWeakSubstitutionSyntax ArithmeticWeakSubstitutionBetaValues ArithmeticNormalizedProgram ArithmeticSubstitutionNodeView.
Module ArithmeticWeakSubstitutionBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakSubstitutionSetup.ArithmeticWeakSubstitutionSetup ArithmeticWeakSubstitutionSyntax.ArithmeticWeakSubstitutionSyntax.
Definition with_application G P n k v ann body arg da du u a b f arg1 va
 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HV:derives G (scoped P n v))
 (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [da]))
 (HE:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [du]))
 (HA:derives G (scoped P (Succ n) ann)) (HB:derives G (scoped P (Succ (Succ n)) body))
 (HC:derives G (scoped P (Succ n) arg)) (HS:derives G (substituted P Zero arg body u))
 (HU:derives G (scoped P (Succ n) u)) (HY:derives G (substituted P k v u b))
 (IP:derives G (ArithmeticSubstitutionNodeView.point AppNode (src_original P) (Succ (src_bound P)) k v (binary TLam ann body) arg a f arg1 va))
 (HW:derives G (Le (query WeakTarget [n;a;binary SContract da du;b]) (out_aux_bound P))) : derives G (output P n a (binary SContract da du) b).
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view G LamNode (src_bound P) (src_original P) k v ann body f (source_original G P HM) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ IP)))) as HL.
 pose proof (push 3 (src_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
 pose proof (push 3 (src_bound P) G _ HK) as PHK;unfold raise in PHK.
 pose proof (push 3 (src_bound P) G _ HV) as PHV;unfold raise in PHV. rewrite scoped_rename in PHV.
 pose proof (push 3 (src_bound P) G _ HD) as PHD;unfold raise in PHD. rewrite fact_rename in PHD;cbn [map rename_term] in PHD.
 pose proof (push 3 (src_bound P) G _ HE) as PHE;unfold raise in PHE. rewrite fact_rename in PHE;cbn [map rename_term] in PHE.
 pose proof (push 3 (src_bound P) G _ HA) as PHA;unfold raise in PHA. rewrite scoped_rename in PHA;cbn [rename_term] in PHA.
 pose proof (push 3 (src_bound P) G _ HB) as PHB;unfold raise in PHB. rewrite scoped_rename in PHB;cbn [rename_term] in PHB.
 pose proof (push 3 (src_bound P) G _ HC) as PHC;unfold raise in PHC. rewrite scoped_rename in PHC;cbn [rename_term] in PHC.
 pose proof (push 3 (src_bound P) G _ HU) as PHU;unfold raise in PHU. rewrite scoped_rename in PHU;cbn [rename_term] in PHU.
 pose proof (push 3 (src_bound P) G _ HS) as PHS;unfold raise in PHS. rewrite substituted_rename in PHS;cbn [rename_term] in PHS.
 pose proof (push 3 (src_bound P) G _ HY) as PHY;unfold raise in PHY. rewrite substituted_rename in PHY;cbn [rename_term] in PHY.
 pose proof (push 3 (src_bound P) G _ IP) as PIP;unfold raise in PIP. rewrite ArithmeticSubstitutionNodeView.point_rename,binary_rename in PIP.
 pose proof (push 3 (src_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite binary_rename in PHW.
 unfold ArithmeticSubstitutionNodeView.result in HL;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HL].
 unfold raise;rewrite output_rename,binary_rename.
 eapply (ArithmeticWeakSubstitutionBetaValues.values_complete _ (up_parameters 3 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHV|apply under;exact PHD|apply under;exact PHE|apply under;exact PHA|apply under;exact PHB|apply under;exact PHC|apply under;exact PHS|apply under;exact PHU|apply under;exact PHY|apply under;exact PIP|apply here|apply under;exact PHW].
Defined.
Definition beta_complete G P n k v ann body arg da du u a b
 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HV:derives G (scoped P n v))
 (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [da]))
 (HE:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [du]))
 (HA:derives G (scoped P (Succ n) ann)) (HB:derives G (scoped P (Succ (Succ n)) body))
 (HC:derives G (scoped P (Succ n) arg)) (HS:derives G (substituted P Zero arg body u))
 (HU:derives G (scoped P (Succ n) u)) (HY:derives G (substituted P k v u b))
 (Hinput:derives G (substituted P k v (binary TApp (binary TLam ann body) arg) a))
 (HW:derives G (Le (query WeakTarget [n;a;binary SContract da du;b]) (out_aux_bound P))) : derives G (output P n a (binary SContract da du) b).
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view G AppNode (src_bound P) (src_original P) k v (binary TLam ann body) arg a (source_original G P HM) Hinput) as HL.
 pose proof (push 3 (src_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
 pose proof (push 3 (src_bound P) G _ HK) as PHK;unfold raise in PHK.
 pose proof (push 3 (src_bound P) G _ HV) as PHV;unfold raise in PHV. rewrite scoped_rename in PHV.
 pose proof (push 3 (src_bound P) G _ HD) as PHD;unfold raise in PHD. rewrite fact_rename in PHD;cbn [map rename_term] in PHD.
 pose proof (push 3 (src_bound P) G _ HE) as PHE;unfold raise in PHE. rewrite fact_rename in PHE;cbn [map rename_term] in PHE.
 pose proof (push 3 (src_bound P) G _ HA) as PHA;unfold raise in PHA. rewrite scoped_rename in PHA;cbn [rename_term] in PHA.
 pose proof (push 3 (src_bound P) G _ HB) as PHB;unfold raise in PHB. rewrite scoped_rename in PHB;cbn [rename_term] in PHB.
 pose proof (push 3 (src_bound P) G _ HC) as PHC;unfold raise in PHC. rewrite scoped_rename in PHC;cbn [rename_term] in PHC.
 pose proof (push 3 (src_bound P) G _ HU) as PHU;unfold raise in PHU. rewrite scoped_rename in PHU;cbn [rename_term] in PHU.
 pose proof (push 3 (src_bound P) G _ HS) as PHS;unfold raise in PHS. rewrite substituted_rename in PHS;cbn [rename_term] in PHS.
 pose proof (push 3 (src_bound P) G _ HY) as PHY;unfold raise in PHY. rewrite substituted_rename in PHY;cbn [rename_term] in PHY.
 pose proof (push 3 (src_bound P) G _ Hinput) as PHinput;unfold raise in PHinput. rewrite substituted_rename,!binary_rename in PHinput.
 pose proof (push 3 (src_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite binary_rename in PHW.
 unfold ArithmeticSubstitutionNodeView.result in HL;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HL].
 unfold raise;rewrite output_rename,binary_rename.
 eapply (with_application _ (up_parameters 3 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHV|apply under;exact PHD|apply under;exact PHE|apply under;exact PHA|apply under;exact PHB|apply under;exact PHC|apply under;exact PHS|apply under;exact PHU|apply under;exact PHY|apply here|apply under;exact PHW].
Defined.

End ArithmeticWeakSubstitutionBeta.
