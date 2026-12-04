(** Apply the smaller-target induction hypotheses to both actual annotated children. Their scopes, structural sizes and binder replacements come from the original relation views; combine the resulting bounded counts in the same common tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds ArithmeticCountedStandardCarrier ArithmeticCountedStandardNodeCore ArithmeticCountedSubstitutionModels ArithmeticSubstitutionNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticTermNodesViews ArithmeticStandardSubstitutionBudget ArithmeticScopeViews ArithmeticScopeWeakeningSteps ArithmeticHeadPathProgram ArithmeticHeadSubstitutionOperations.
Module ArithmeticCountedStandardNodeValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax.ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds.ArithmeticCountedStandardBounds ArithmeticCountedStandardCarrier.ArithmeticCountedStandardCarrier ArithmeticStandardSubstitutionBudget.ArithmeticStandardSubstitutionBudget.

Definition children_scope G q P n x y (HM:derives G (conditions P)) (HS:derives G (scope P n (binary (tag q) x y))) :
 derives G (And (scope P n x) (scope P (next q n) y)).
Proof. pose proof (ArithmeticScopeViews.node_children G q (raw_source_bound P) (raw_source_table P) (Succ n) x y (ArithmeticCountedSubstitutionModels.raw_source_model G P HM) HS) as C;destruct q;exact C. Defined.
Definition values G q P n k u v l t h a b i j x y z out1 out2 r aa bb u1 xx yy v1 s1 s2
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
 (OP:derives G (ArithmeticSubstitutionNodeView.point q (sub_table P) (Succ (sub_bound P)) k v x y out2 xx yy v1))
 (NP:derives G (ArithmeticTermNodesViews.point (nodes_bound P) (nodes_table P) z x y s1 s2)) : derives G (result P n out1 out2 (Add h (Add i j)) z l).
Proof.

 pose proof (children_scope G q P n x y HM HS) as C.
 pose proof (ArithmeticCountedStandardNodeCore.next_replacement G q P n u v l u1 v1 HM
 (ArithmeticCountedStandardNodeCore.raw_index G P n a i x HM HA) HV
 (and_left _ _ _ (and_right _ _ _ IP)) (and_left _ _ _ (and_right _ _ _ OP))) as RV.
 eapply (ArithmeticCountedStandardNodeCore.results G q P n out1 r out2 h i j z l aa bb xx yy s1 s2);
 [exact HM|exact (source_index G P n a i x HA)|exact BN|exact (sub_bound_field G P k u t out1 3 HI)|exact (sub_bound_field G P k v _ out2 3 HO)|
 eapply and_left;exact IP|eapply and_left;exact OP|exact (head_transport G P n k u v l t h _ out1 r HM HK HV HP HI HJ)|eapply and_left;exact NP| |].
 - exact (use_at G P x n k u v l a i s1 aa xx H1 HK HV (and_left _ _ _ C) HA
   (and_left _ _ _ (and_right _ _ _ NP)) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ IP))) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ OP)))).
 - exact (use_at G P y (next q n) (next q k) u1 v1 l b j s2 bb yy H2 (ArithmeticScopeWeakeningSteps.next_monotone G q k n HK) RV
   (and_right _ _ _ C) HB (and_right _ _ _ (and_right _ _ _ NP))
   (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ IP))) (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ OP)))).
Defined.
Definition with_views G q P n k u v l t h a b i j x y z out1 out2 r aa bb u1 xx yy v1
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
 (OP:derives G (ArithmeticSubstitutionNodeView.point q (sub_table P) (Succ (sub_bound P)) k v x y out2 xx yy v1))
 (HZ:derives G (size P (binary (tag q) x y) z)) : derives G (result P n out1 out2 (Add h (Add i j)) z l).
Proof.

 pose proof (ArithmeticTermNodesViews.node_view G q (nodes_bound P) (nodes_table P) x y z (node_model G P HM) HZ) as V.
 pose proof (push 2 (nodes_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (push 2 (nodes_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (push 2 (nodes_bound P) G _ HV) as PHV;unfold raise in PHV;rewrite replacement_rename in PHV;cbn [rename_formula rename_term] in PHV.
 pose proof (push 2 (nodes_bound P) G _ BN) as PBN;unfold raise in PBN;cbn [rename_formula rename_term] in PBN.
 pose proof (push 2 (nodes_bound P) G _ H1) as PH1;unfold raise in PH1;rewrite at_rename in PH1;cbn [rename_formula rename_term] in PH1.
 pose proof (push 2 (nodes_bound P) G _ H2) as PH2;unfold raise in PH2;rewrite at_rename in PH2;cbn [rename_formula rename_term] in PH2.
 pose proof (push 2 (nodes_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite scope_rename,binary_rename in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (push 2 (nodes_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in PHP;cbn [rename_formula rename_term] in PHP.
 pose proof (push 2 (nodes_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite source_rename in PHA;cbn [rename_formula rename_term] in PHA.
 pose proof (push 2 (nodes_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite source_rename,next_rename in PHB;cbn [rename_formula rename_term] in PHB.
 pose proof (push 2 (nodes_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite substituted_rename in PHI;cbn [rename_formula rename_term] in PHI.
 pose proof (push 2 (nodes_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite substituted_rename,binary_rename in PHO;cbn [rename_formula rename_term] in PHO.
 pose proof (push 2 (nodes_bound P) G _ HJ) as PHJ;unfold raise in PHJ;rewrite substituted_rename,binary_rename in PHJ;cbn [rename_formula rename_term] in PHJ.
 pose proof (push 2 (nodes_bound P) G _ IP) as PIP;unfold raise in PIP;rewrite ArithmeticSubstitutionNodeView.point_rename in PIP;cbn [rename_formula rename_term] in PIP.
 pose proof (push 2 (nodes_bound P) G _ OP) as POP;unfold raise in POP;rewrite ArithmeticSubstitutionNodeView.point_rename in POP;cbn [rename_formula rename_term] in POP.
 pose proof (push 2 (nodes_bound P) G _ HZ) as PHZ;unfold raise in PHZ;rewrite size_rename,binary_rename in PHZ;cbn [rename_formula rename_term] in PHZ.

 unfold ArithmeticTermNodesViews.view in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
 unfold raise;rewrite result_rename;cbn [rename_term].
 eapply (values _ q (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHV|apply under;exact PBN|apply under;exact PH1|apply under;exact PH2|apply under;exact PHS|apply under;exact PHP|apply under;exact PHA|apply under;exact PHB|apply under;exact PHI|apply under;exact PHO|apply under;exact PHJ|apply under;exact PIP|apply under;exact POP|apply here].
Defined.

End ArithmeticCountedStandardNodeValues.
