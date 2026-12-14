(** Complete counted substitution at Standard leaves. Construct the intermediate original substitution, prepend the exact-count head path and charge the leaf replacement against its actual structural count one. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds ArithmeticCountedStandardCarrier ArithmeticCountedLeafReduction ArithmeticCountedVariableReduction ArithmeticStandardHeadPrepend ArithmeticStandardSubstitutionBudget ArithmeticHeadPathProgram ArithmeticTermNodesViews ArithmeticHeadSubstitutionOperations.
Module ArithmeticCountedStandardLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax.ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds.ArithmeticCountedStandardBounds ArithmeticCountedStandardCarrier.ArithmeticCountedStandardCarrier ArithmeticStandardSubstitutionBudget.ArithmeticStandardSubstitutionBudget.

Definition leaf_charge G h c z l (HC:derives G (Le c l)) (HZ:derives G (Eq z (Succ Zero))) : derives G (Le (Add h c) (charge h z l)).
Proof.
 eapply right_equality;[eapply charge_equal;[apply eq_reflexivity|apply symmetry;exact HZ|apply eq_reflexivity]|].
 eapply right_equality;[apply ArithmeticStandardSubstitutionBudget.selected|apply ArithmeticAdditionOrder.right_monotone;exact HC].
Defined.
Definition finish G P n a r b h l z c (HM:derives G (conditions P))
 (HP:derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n a h r))
 (HF:derives G (output P n r c b)) (HC:derives G (Le c l)) (HZ:derives G (Eq z (Succ Zero)))
 (BN:derives G (Le (charge h z l) (normal_bound P))) (BB:derives G (Le b (sub_bound P))) : derives G (result P n a b h z l).
Proof.
 pose proof (leaf_charge G h c z l HC HZ) as BC.
 apply (result_intro G P n a b h z l (Add h c) BC).
 exact (ArithmeticStandardHeadPrepend.prepend G (normal_bound P) (normal_table P) (path_bound P) (path_table P)
 (standard_bound P) (standard_table P) h n a r c b (target_path G P HM) (target_standard G P HM)
 (path_capacity G P HM) (standard_capacity G P HM) (transitive G _ _ _ BC BN)
 (transitive G _ _ _ BB (normal_sub G P HM)) HP HF).
Defined.
Definition from_leaf G P n a r b h l z (HM:derives G (conditions P))
 (HP:derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n a h r))
 (HF:derives G (ArithmeticCountedLeafReduction.result P n r b l)) (HZ:derives G (Eq z (Succ Zero)))
 (BN:derives G (Le (charge h z l) (normal_bound P))) (BB:derives G (Le b (sub_bound P))) : derives G (result P n a b h z l).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite ArithmeticHeadPathProgram.fact_rename in PHP;cbn [rename_formula rename_term] in PHP.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;cbn [rename_formula rename_term] in PHZ.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S BB) as PBB;cbn [rename_formula rename_term] in PBB.

 eapply ex_elim;[exact HF|].
 unfold shift_formula;rewrite result_rename.
 eapply (finish _ (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PHP|eapply and_right;apply here|eapply and_left;apply here|apply under;exact PHZ|apply under;exact PBN|apply under;exact PBB].
Defined.
Definition with_intermediate G (variable:bool) P n k u v l t h idx z a r b
 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HV:derives G (replacement P n u v l))
 (NI:derives G (Le n (old_standard_bound P))) (BN:derives G (Le (charge h z l) (normal_bound P)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) (Succ n) t h (unary (if variable then TVar else TSort) idx)))
 (HZ:derives G (Eq z (Succ Zero)))
 (HI:derives G (substituted P k u t a))
 (HJ:derives G (substituted P k u (unary (if variable then TVar else TSort) idx) r))
 (HO:derives G (substituted P k v (unary (if variable then TVar else TSort) idx) b)) : derives G (result P n a b h z l).
Proof.
 eapply from_leaf;[exact HM|exact (head_transport G P n k u v l t h _ a r HM HK HV HP HI HJ)| |exact HZ|exact BN|exact (sub_bound_field G P k v _ b 3 HO)].
 destruct variable.
 - exact (ArithmeticCountedVariableReduction.variable G P n k u v l idx r b HM NI HV HJ HO).
 - exact (ArithmeticCountedLeafReduction.sort G P n k u v l idx r b HM NI HJ HO).
Defined.
Definition leaf G (variable:bool) P n k u v l t h idx z a b
 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HV:derives G (replacement P n u v l))
 (NI:derives G (Le n (old_standard_bound P))) (BN:derives G (Le (charge h z l) (normal_bound P)))
 (HS:derives G (scope P n (unary (if variable then TVar else TSort) idx)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) (Succ n) t h (unary (if variable then TVar else TSort) idx)))
 (HZ:derives G (size P (unary (if variable then TVar else TSort) idx) z))
 (HI:derives G (substituted P k u t a))
 (HO:derives G (substituted P k v (unary (if variable then TVar else TSort) idx) b)) : derives G (result P n a b h z l).
Proof.
 pose proof (ArithmeticTermNodesViews.leaf_count G variable (nodes_bound P) (nodes_table P) idx z (node_model G P HM) HZ) as EZ.
 pose proof (new_substitution G P n k u v l (unary (if variable then TVar else TSort) idx) HM HK HV HS) as V.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite replacement_rename in PHV;cbn [rename_formula rename_term] in PHV.
 pose proof (renaming _ _ Datatypes.S NI) as PNI;cbn [rename_formula rename_term] in PNI.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite ArithmeticHeadPathProgram.fact_rename,unary_rename in PHP;cbn [rename_formula rename_term] in PHP.
 pose proof (renaming _ _ Datatypes.S EZ) as PEZ;cbn [rename_formula rename_term] in PEZ.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite substituted_rename in PHI;cbn [rename_formula rename_term] in PHI.
 pose proof (renaming _ _ Datatypes.S HO) as PHO;rewrite substituted_rename,unary_rename in PHO;cbn [rename_formula rename_term] in PHO.

 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite result_rename.
 eapply (with_intermediate _ variable (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHV|apply under;exact PNI|apply under;exact PBN|apply under;exact PHP|apply under;exact PEZ|apply under;exact PHI| |apply under;exact PHO].
 match goal with |-derives (?A::?C) _=>refine (eq_rect _ (fun F=>derives (A::C) F) (and_right _ _ _ (here C A)) _ _) end.
 unfold ArithmeticHeadSubstitutionOperations.substituted,substituted,shift_term;rewrite unary_rename;reflexivity.
Defined.

End ArithmeticCountedStandardLeaves.
