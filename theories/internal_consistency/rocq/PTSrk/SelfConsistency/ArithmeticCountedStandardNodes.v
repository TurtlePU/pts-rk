(** Complete all three Standard binary-node cases. Construct the intermediate substitution from derived scope, invert both actual substitutions and the structural counting graph, and discharge both recursive children with their genuine binder links. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds ArithmeticCountedStandardCarrier ArithmeticCountedStandardNodeCore ArithmeticCountedSubstitutionModels ArithmeticSubstitutionNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticTermNodesViews ArithmeticStandardSubstitutionBudget ArithmeticScopeViews ArithmeticScopeWeakeningSteps ArithmeticHeadPathProgram ArithmeticHeadSubstitutionOperations ArithmeticCountedStandardNodeValues.
Module ArithmeticCountedStandardNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax.ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds.ArithmeticCountedStandardBounds ArithmeticCountedStandardCarrier.ArithmeticCountedStandardCarrier ArithmeticStandardSubstitutionBudget.ArithmeticStandardSubstitutionBudget.
Definition with_input G q P n k u v l t h a b i j x y z out1 out2 r aa bb u1
 (HM:derives G (conditions P))
 (HK:derives G (Le k n))
 (HV:derives G (replacement P n u v l))
 (BN:derives G (Le (charge (Add h (Add i j)) z l) (normal_bound P)))
 (H1:derives G (at_code P x))
 (H2:derives G (at_code P y))
 (HS:derives G (scope P n (binary (tag q) x y)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) (Succ n) t h (binary (tag q) a b)))
 (HA:derives G (source P n a i x))
 (HB:derives G (source P (next q n) b j y))
 (HI:derives G (substituted P k u t out1))
 (HO:derives G (substituted P k v (binary (tag q) x y) out2))
 (HJ:derives G (substituted P k u (binary (tag q) a b) r))
 (IP:derives G (ArithmeticSubstitutionNodeView.point q (sub_table P) (Succ (sub_bound P)) k u a b r aa bb u1))
 (HZ:derives G (size P (binary (tag q) x y) z)) : derives G (result P n out1 out2 (Add h (Add i j)) z l).
Proof.

 pose proof (ArithmeticSubstitutionNodeView.node_view G q (sub_bound P) (sub_table P) k v x y out2 (ArithmeticCountedSubstitutionModels.sub_model G P HM) HO) as V.
 pose proof (push 3 (sub_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (push 3 (sub_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 3 (sub_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite replacement_rename in PHV;cbn [rename_formula rename_term] in PHV.
 pose proof (push 3 (sub_bound P) G _ BN) as PBN;unfold raise in PBN;cbn [rename_formula rename_term] in PBN.
 pose proof (push 3 (sub_bound P) G _ H1) as PH1;unfold raise in PH1;rewrite at_rename in PH1;cbn [rename_formula rename_term] in PH1.
 pose proof (push 3 (sub_bound P) G _ H2) as PH2;unfold raise in PH2;rewrite at_rename in PH2;cbn [rename_formula rename_term] in PH2.
 pose proof (push 3 (sub_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite scope_rename,binary_rename in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (push 3 (sub_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in PHP;cbn [rename_formula rename_term] in PHP.
 pose proof (push 3 (sub_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite source_rename in PHA;cbn [rename_formula rename_term] in PHA.
 pose proof (push 3 (sub_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite source_rename,next_rename in PHB;cbn [rename_formula rename_term] in PHB.
 pose proof (push 3 (sub_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite substituted_rename in PHI;cbn [rename_formula rename_term] in PHI.
 pose proof (push 3 (sub_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite substituted_rename,binary_rename in PHO;cbn [rename_formula rename_term] in PHO.
 pose proof (push 3 (sub_bound P) G _ HJ) as PHJ;unfold raise in PHJ;rewrite substituted_rename,binary_rename in PHJ;cbn [rename_formula rename_term] in PHJ.
 pose proof (push 3 (sub_bound P) G _ IP) as PIP;unfold raise in PIP;rewrite ArithmeticSubstitutionNodeView.point_rename in PIP;cbn [rename_formula rename_term] in PIP.
 pose proof (push 3 (sub_bound P) G _ HZ) as PHZ;unfold raise in PHZ;rewrite size_rename,binary_rename in PHZ;cbn [rename_formula rename_term] in PHZ.

 unfold ArithmeticSubstitutionNodeView.result in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 unfold raise;rewrite result_rename;cbn [rename_term].
 eapply (ArithmeticCountedStandardNodeValues.with_views _ q (up_parameters 3 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHV|apply under;exact PBN|apply under;exact PH1|apply under;exact PH2|apply under;exact PHS|apply under;exact PHP|apply under;exact PHA|apply under;exact PHB|apply under;exact PHI|apply under;exact PHO|apply under;exact PHJ|apply under;exact PIP|apply here|apply under;exact PHZ].
Defined.
Definition with_intermediate G q P n k u v l t h a b i j x y z out1 out2 r
 (HM:derives G (conditions P))
 (HK:derives G (Le k n))
 (HV:derives G (replacement P n u v l))
 (BN:derives G (Le (charge (Add h (Add i j)) z l) (normal_bound P)))
 (H1:derives G (at_code P x))
 (H2:derives G (at_code P y))
 (HS:derives G (scope P n (binary (tag q) x y)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) (Succ n) t h (binary (tag q) a b)))
 (HA:derives G (source P n a i x))
 (HB:derives G (source P (next q n) b j y))
 (HI:derives G (substituted P k u t out1))
 (HO:derives G (substituted P k v (binary (tag q) x y) out2))
 (HJ:derives G (substituted P k u (binary (tag q) a b) r))
 (HZ:derives G (size P (binary (tag q) x y) z)) : derives G (result P n out1 out2 (Add h (Add i j)) z l).
Proof.

 pose proof (ArithmeticSubstitutionNodeView.node_view G q (sub_bound P) (sub_table P) k u a b r (ArithmeticCountedSubstitutionModels.sub_model G P HM) HJ) as V.
 pose proof (push 3 (sub_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (push 3 (sub_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 3 (sub_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite replacement_rename in PHV;cbn [rename_formula rename_term] in PHV.
 pose proof (push 3 (sub_bound P) G _ BN) as PBN;unfold raise in PBN;cbn [rename_formula rename_term] in PBN.
 pose proof (push 3 (sub_bound P) G _ H1) as PH1;unfold raise in PH1;rewrite at_rename in PH1;cbn [rename_formula rename_term] in PH1.
 pose proof (push 3 (sub_bound P) G _ H2) as PH2;unfold raise in PH2;rewrite at_rename in PH2;cbn [rename_formula rename_term] in PH2.
 pose proof (push 3 (sub_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite scope_rename,binary_rename in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (push 3 (sub_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in PHP;cbn [rename_formula rename_term] in PHP.
 pose proof (push 3 (sub_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite source_rename in PHA;cbn [rename_formula rename_term] in PHA.
 pose proof (push 3 (sub_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite source_rename,next_rename in PHB;cbn [rename_formula rename_term] in PHB.
 pose proof (push 3 (sub_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite substituted_rename in PHI;cbn [rename_formula rename_term] in PHI.
 pose proof (push 3 (sub_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite substituted_rename,binary_rename in PHO;cbn [rename_formula rename_term] in PHO.
 pose proof (push 3 (sub_bound P) G _ HJ) as PHJ;unfold raise in PHJ;rewrite substituted_rename,binary_rename in PHJ;cbn [rename_formula rename_term] in PHJ.
 pose proof (push 3 (sub_bound P) G _ HZ) as PHZ;unfold raise in PHZ;rewrite size_rename,binary_rename in PHZ;cbn [rename_formula rename_term] in PHZ.

 unfold ArithmeticSubstitutionNodeView.result in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 unfold raise;rewrite result_rename;cbn [rename_term].
 eapply (with_input _ q (up_parameters 3 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHV|apply under;exact PBN|apply under;exact PH1|apply under;exact PH2|apply under;exact PHS|apply under;exact PHP|apply under;exact PHA|apply under;exact PHB|apply under;exact PHI|apply under;exact PHO|apply under;exact PHJ|apply here|apply under;exact PHZ].
Defined.
Definition node G q P n k u v l t h a b i j x y z out1 out2
 (HM:derives G (conditions P))
 (HK:derives G (Le k n))
 (HV:derives G (replacement P n u v l))
 (BN:derives G (Le (charge (Add h (Add i j)) z l) (normal_bound P)))
 (H1:derives G (at_code P x))
 (H2:derives G (at_code P y))
 (HS:derives G (scope P n (binary (tag q) x y)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) (Succ n) t h (binary (tag q) a b)))
 (HA:derives G (source P n a i x))
 (HB:derives G (source P (next q n) b j y))
 (HI:derives G (substituted P k u t out1))
 (HO:derives G (substituted P k v (binary (tag q) x y) out2))
 (HZ:derives G (size P (binary (tag q) x y) z)) : derives G (result P n out1 out2 (Add h (Add i j)) z l).
Proof.

 pose proof (new_substitution G P n k u v l (binary (tag q) a b) HM HK HV
 (intermediate_scope G P q n t h a b i j x y HM HP HA HB HS)) as V.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite replacement_rename in PHV;cbn [rename_formula rename_term] in PHV.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S H1) as PH1;rewrite at_rename in PH1;cbn [rename_formula rename_term] in PH1.
 pose proof (renaming _ _ Datatypes.S H2) as PH2;rewrite at_rename in PH2;cbn [rename_formula rename_term] in PH2.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite scope_rename,binary_rename in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in PHP;cbn [rename_formula rename_term] in PHP.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;rewrite source_rename in PHA;cbn [rename_formula rename_term] in PHA.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;rewrite source_rename,next_rename in PHB;cbn [rename_formula rename_term] in PHB.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite substituted_rename in PHI;cbn [rename_formula rename_term] in PHI.
 pose proof (renaming _ _ Datatypes.S HO) as PHO;rewrite substituted_rename,binary_rename in PHO;cbn [rename_formula rename_term] in PHO.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;rewrite size_rename,binary_rename in PHZ;cbn [rename_formula rename_term] in PHZ.

 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite result_rename;cbn [rename_term].
 eapply (with_intermediate _ q (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHV|apply under;exact PBN|apply under;exact PH1|apply under;exact PH2|apply under;exact PHS|apply under;exact PHP|apply under;exact PHA|apply under;exact PHB|apply under;exact PHI|apply under;exact PHO| |apply under;exact PHZ].

 match goal with |-derives (?A::?C) _=>refine (eq_rect _ (fun F=>derives (A::C) F) (and_right _ _ _ (here C A)) _ _) end.
 unfold ArithmeticHeadSubstitutionOperations.substituted,substituted,shift_term;rewrite binary_rename;reflexivity.
Defined.

End ArithmeticCountedStandardNodes.
