(** Construct the actual intermediate offset and recover both annotated node views before standard transport. No intermediate existence or target reduction premise is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetCarrier ArithmeticStandardOffsetNodeValues ArithmeticOffsetShiftNodeView ArithmeticHeadPathProgram ArithmeticStandardProgram.
Module ArithmeticStandardOffsetNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetCarrier.ArithmeticStandardOffsetCarrier.
Definition with_input G q P n k e t h a b i j x y u r v aa bb
 (HM:derives G (conditions P))
 (HK:derives G (Le k n))
 (HD:derives G (Le e (src_bound P)))
 (H1:derives G (at_code P x))
 (H2:derives G (at_code P y))
 (HS:derives G (scope P n (binary (tag q) x y)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) n t h (binary (tag q) a b)))
 (HA:derives G (source P n a i x))
 (HB:derives G (source P (next q n) b j y))
 (HI:derives G (shifted P k e t u))
 (HJ:derives G (shifted P k e (binary (tag q) a b) r))
 (IP:derives G (ArithmeticOffsetShiftNodeView.point q (offset_table P) (Succ (offset_bound P)) k e a b r aa bb))
 (HO:derives G (shifted P k e (binary (tag q) x y) v))
 (BC:derives G (Le (ArithmeticStandardProgram.query (Add n e) u (Add h (Add i j)) v) (new_standard_bound P))) : derives G (output P n e u (Add h (Add i j)) v).
Proof.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G q (offset_bound P) (offset_syntax P) (Succ (offset_bound P)) (offset_table P) k e x y v (offset_model G P HM) HO) as V.
 pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 2 (offset_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (push 2 (offset_bound P) G _ HD) as PHD;unfold raise in PHD;cbn [rename_formula] in PHD;cbn [rename_term map] in PHD.
 pose proof (push 2 (offset_bound P) G _ H1) as PH1;unfold raise in PH1;cbn [rename_formula] in PH1;rewrite at_rename in PH1;cbn [rename_term map] in PH1.
 pose proof (push 2 (offset_bound P) G _ H2) as PH2;unfold raise in PH2;cbn [rename_formula] in PH2;rewrite at_rename in PH2;cbn [rename_term map] in PH2.
 pose proof (push 2 (offset_bound P) G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula] in PHS;rewrite scope_rename,binary_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (push 2 (offset_bound P) G _ HP) as PHP;unfold raise in PHP;cbn [rename_formula] in PHP;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in PHP;cbn [rename_term map] in PHP.
 pose proof (push 2 (offset_bound P) G _ HA) as PHA;unfold raise in PHA;cbn [rename_formula] in PHA;rewrite source_rename in PHA;cbn [rename_term map] in PHA.
 pose proof (push 2 (offset_bound P) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite source_rename,next_rename in PHB;cbn [rename_term map] in PHB.
 pose proof (push 2 (offset_bound P) G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula] in PHI;rewrite shifted_rename in PHI;cbn [rename_term map] in PHI.
 pose proof (push 2 (offset_bound P) G _ HJ) as PHJ;unfold raise in PHJ;cbn [rename_formula] in PHJ;rewrite shifted_rename,binary_rename in PHJ;cbn [rename_term map] in PHJ.
 pose proof (push 2 (offset_bound P) G _ IP) as PIP;unfold raise in PIP;cbn [rename_formula] in PIP;rewrite ArithmeticOffsetShiftNodeView.point_rename in PIP;cbn [rename_term map] in PIP.
 pose proof (push 2 (offset_bound P) G _ HO) as PHO;unfold raise in PHO;cbn [rename_formula] in PHO;rewrite shifted_rename,binary_rename in PHO;cbn [rename_term map] in PHO.
 pose proof (push 2 (offset_bound P) G _ BC) as PBC;unfold raise in PBC;unfold ArithmeticStandardProgram.query in PBC;cbn [rename_formula] in PBC;rewrite invoke_rename in PBC;cbn [rename_term map] in PBC.
 unfold ArithmeticOffsetShiftNodeView.result in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 unfold raise;rewrite output_rename;cbn [rename_term].
 eapply (ArithmeticStandardOffsetNodeValues.values _ q (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHD|apply under;exact PH1|apply under;exact PH2|apply under;exact PHS|apply under;exact PHP|apply under;exact PHA|apply under;exact PHB|apply under;exact PHI|apply under;exact PHJ|apply under;exact PIP|apply here|apply under;exact PBC].
Defined.
Definition with_intermediate G q P n k e t h a b i j x y u r v
 (HM:derives G (conditions P))
 (HK:derives G (Le k n))
 (HD:derives G (Le e (src_bound P)))
 (H1:derives G (at_code P x))
 (H2:derives G (at_code P y))
 (HS:derives G (scope P n (binary (tag q) x y)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) n t h (binary (tag q) a b)))
 (HA:derives G (source P n a i x))
 (HB:derives G (source P (next q n) b j y))
 (HI:derives G (shifted P k e t u))
 (HJ:derives G (shifted P k e (binary (tag q) a b) r))
 (HO:derives G (shifted P k e (binary (tag q) x y) v))
 (BC:derives G (Le (ArithmeticStandardProgram.query (Add n e) u (Add h (Add i j)) v) (new_standard_bound P))) : derives G (output P n e u (Add h (Add i j)) v).
Proof.
 pose proof (ArithmeticOffsetShiftNodeView.node_view G q (offset_bound P) (offset_syntax P) (Succ (offset_bound P)) (offset_table P) k e a b r (offset_model G P HM) HJ) as V.
 pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 2 (offset_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (push 2 (offset_bound P) G _ HD) as PHD;unfold raise in PHD;cbn [rename_formula] in PHD;cbn [rename_term map] in PHD.
 pose proof (push 2 (offset_bound P) G _ H1) as PH1;unfold raise in PH1;cbn [rename_formula] in PH1;rewrite at_rename in PH1;cbn [rename_term map] in PH1.
 pose proof (push 2 (offset_bound P) G _ H2) as PH2;unfold raise in PH2;cbn [rename_formula] in PH2;rewrite at_rename in PH2;cbn [rename_term map] in PH2.
 pose proof (push 2 (offset_bound P) G _ HS) as PHS;unfold raise in PHS;cbn [rename_formula] in PHS;rewrite scope_rename,binary_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (push 2 (offset_bound P) G _ HP) as PHP;unfold raise in PHP;cbn [rename_formula] in PHP;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in PHP;cbn [rename_term map] in PHP.
 pose proof (push 2 (offset_bound P) G _ HA) as PHA;unfold raise in PHA;cbn [rename_formula] in PHA;rewrite source_rename in PHA;cbn [rename_term map] in PHA.
 pose proof (push 2 (offset_bound P) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite source_rename,next_rename in PHB;cbn [rename_term map] in PHB.
 pose proof (push 2 (offset_bound P) G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula] in PHI;rewrite shifted_rename in PHI;cbn [rename_term map] in PHI.
 pose proof (push 2 (offset_bound P) G _ HJ) as PHJ;unfold raise in PHJ;cbn [rename_formula] in PHJ;rewrite shifted_rename,binary_rename in PHJ;cbn [rename_term map] in PHJ.
 pose proof (push 2 (offset_bound P) G _ HO) as PHO;unfold raise in PHO;cbn [rename_formula] in PHO;rewrite shifted_rename,binary_rename in PHO;cbn [rename_term map] in PHO.
 pose proof (push 2 (offset_bound P) G _ BC) as PBC;unfold raise in PBC;unfold ArithmeticStandardProgram.query in PBC;cbn [rename_formula] in PBC;rewrite invoke_rename in PBC;cbn [rename_term map] in PBC.
 unfold ArithmeticOffsetShiftNodeView.result in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 unfold raise;rewrite output_rename;cbn [rename_term].
 eapply (with_input _ q (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHD|apply under;exact PH1|apply under;exact PH2|apply under;exact PHS|apply under;exact PHP|apply under;exact PHA|apply under;exact PHB|apply under;exact PHI|apply under;exact PHJ|apply here|apply under;exact PHO|apply under;exact PBC].
Defined.
Definition node G q P n k e t h a b i j x y u v
 (HM:derives G (conditions P))
 (HK:derives G (Le k n))
 (HD:derives G (Le e (src_bound P)))
 (H1:derives G (at_code P x))
 (H2:derives G (at_code P y))
 (HS:derives G (scope P n (binary (tag q) x y)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) n t h (binary (tag q) a b)))
 (HA:derives G (source P n a i x))
 (HB:derives G (source P (next q n) b j y))
 (HI:derives G (shifted P k e t u))
 (HO:derives G (shifted P k e (binary (tag q) x y) v))
 (BC:derives G (Le (ArithmeticStandardProgram.query (Add n e) u (Add h (Add i j)) v) (new_standard_bound P))) : derives G (output P n e u (Add h (Add i j)) v).
Proof.
 pose proof (new_offset G P n k e (binary (tag q) a b) HM HK HD (intermediate_scope G P q n t h a b i j x y HM HP HA HB HS)) as V.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK;cbn [rename_term map] in PHK.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;cbn [rename_formula] in PHD;cbn [rename_term map] in PHD.
 pose proof (renaming _ _ Datatypes.S H1) as PH1;cbn [rename_formula] in PH1;rewrite at_rename in PH1;cbn [rename_term map] in PH1.
 pose proof (renaming _ _ Datatypes.S H2) as PH2;cbn [rename_formula] in PH2;rewrite at_rename in PH2;cbn [rename_term map] in PH2.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;cbn [rename_formula] in PHS;rewrite scope_rename,binary_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;cbn [rename_formula] in PHP;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in PHP;cbn [rename_term map] in PHP.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;cbn [rename_formula] in PHA;rewrite source_rename in PHA;cbn [rename_term map] in PHA.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;cbn [rename_formula] in PHB;rewrite source_rename,next_rename in PHB;cbn [rename_term map] in PHB.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;cbn [rename_formula] in PHI;rewrite shifted_rename in PHI;cbn [rename_term map] in PHI.
 pose proof (renaming _ _ Datatypes.S HO) as PHO;cbn [rename_formula] in PHO;rewrite shifted_rename,binary_rename in PHO;cbn [rename_term map] in PHO.
 pose proof (renaming _ _ Datatypes.S BC) as PBC;unfold ArithmeticStandardProgram.query in PBC;cbn [rename_formula] in PBC;rewrite invoke_rename in PBC;cbn [rename_term map] in PBC.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite output_rename;cbn [rename_term].
 eapply (with_intermediate _ q (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHD|apply under;exact PH1|apply under;exact PH2|apply under;exact PHS|apply under;exact PHP|apply under;exact PHA|apply under;exact PHB|apply under;exact PHI|match goal with |-derives (?A::?C) _=>refine (eq_rect _ (fun F=>derives (A::C) F) (and_right _ _ _ (and_right _ _ _ (here C A))) _ _) end;unfold shifted,shift_term;rewrite binary_rename;reflexivity|apply under;exact PHO|apply under;exact PBC].
Defined.

End ArithmeticStandardOffsetNodes.
