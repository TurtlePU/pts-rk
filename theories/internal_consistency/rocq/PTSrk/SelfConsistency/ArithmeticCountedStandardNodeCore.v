(** Common-table assembly of both counted Standard children and the exact head prefix. Binder links preserve the reducing replacement; the resulting count obeys the actual structural node equation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds ArithmeticCountedReplacementSuccessor ArithmeticSubstitutionBinaryConstructors ArithmeticStandardConstructors ArithmeticStandardBounds ArithmeticStandardSubstitutionBudget ArithmeticHeadPathProgram.
Module ArithmeticCountedStandardNodeCore.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax.ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds.ArithmeticCountedStandardBounds ArithmeticStandardSubstitutionBudget.ArithmeticStandardSubstitutionBudget.

Definition replacement_equal G P n u v l x y (HU:derives G (Eq u x)) (HV:derives G (Eq v y))
 (HR:derives G (replacement P n u v l)) : derives G (replacement P n x y l).
Proof.
 pose proof (eq_subst G u x (replacement (rename_parameters Datatypes.S P) (shift_term n) (Var 0) (shift_term v) (shift_term l))) as L.
 unfold inst in L;rewrite !replacement_subst,!parameters_inst,!instantiate_shift_term in L;cbn [subst_term replace_zero] in L.
 pose proof (eq_subst G v y (replacement (rename_parameters Datatypes.S P) (shift_term n) (shift_term x) (Var 0) (shift_term l))) as R.
 unfold inst in R;rewrite !replacement_subst,!parameters_inst,!instantiate_shift_term in R;cbn [subst_term replace_zero] in R.
 exact (R HV (L HU HR)).
Defined.
Definition next_replacement G q P n u v l x y (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (raw_source_bound P)))
 (HV:derives G (replacement P n u v l))
 (HU:derives G (ArithmeticSubstitutionBinaryConstructors.link q (sub_table P) (Succ (sub_bound P)) u x))
 (HW:derives G (ArithmeticSubstitutionBinaryConstructors.link q (sub_table P) (Succ (sub_bound P)) v y)) : derives G (replacement P (next q n) x y l).
Proof. destruct q.
 - exact (ArithmeticCountedReplacementSuccessor.successor G P n u v l x y HM HN HV HU HW).
 - exact (ArithmeticCountedReplacementSuccessor.successor G P n u v l x y HM HN HV HU HW).
 - exact (replacement_equal G P n u v l x y HU HW HV).
Defined.
Definition raw_index G P n t j x (HM:derives G (conditions P)) (HF:derives G (source P n t j x)) : derives G (Le (Succ n) (raw_source_bound P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (old_standard_table P) (Succ (old_standard_bound P)) Context [Succ n;t;j;x] 0 HF)|exact (source_scope_capacity G P HM)]. Defined.
Definition node_charge G h i j z l s1 s2 c1 c2 (H1:derives G (Le c1 (charge i s1 l))) (H2:derives G (Le c2 (charge j s2 l)))
 (HZ:derives G (Eq z (Succ (Add s1 s2)))) : derives G (Le (Add h (Add c1 c2)) (charge (Add h (Add i j)) z l)).
Proof. eapply right_equality;[eapply charge_equal;[apply eq_reflexivity|apply symmetry;exact HZ|apply eq_reflexivity]|exact (ArithmeticStandardSubstitutionBudget.node G h i j s1 s2 l c1 c2 H1 H2)]. Defined.
Definition combine G q P n a r b h i j z l aa bb xx yy s1 s2 c1 c2
 (HM:derives G (conditions P)) (NI:derives G (Le n (old_standard_bound P)))
 (BN:derives G (Le (charge (Add h (Add i j)) z l) (normal_bound P)))
 (BA:derives G (Le a (sub_bound P))) (BB:derives G (Le b (sub_bound P)))
 (ER:derives G (Eq r (binary (tag q) aa bb))) (EB:derives G (Eq b (binary (tag q) xx yy)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n a h r))
 (HZ:derives G (Eq z (Succ (Add s1 s2))))
 (HC1:derives G (Le c1 (charge i s1 l))) (HC2:derives G (Le c2 (charge j s2 l)))
 (HL:derives G (output P n aa c1 xx)) (HR:derives G (output P (next q n) bb c2 yy)) : derives G (result P n a b (Add h (Add i j)) z l).
Proof.

 pose proof (node_charge G h i j z l s1 s2 c1 c2 HC1 HC2 HZ) as BC.
 apply (result_intro G P n a b (Add h (Add i j)) z l (Add h (Add c1 c2)) BC).
 eapply output_change;[apply eq_reflexivity|apply eq_reflexivity|apply symmetry;exact EB|].
 eapply (ArithmeticStandardConstructors.binary_intro _ _ _ _ _ q (match q with PiNode=>2|LamNode=>3|AppNode=>4 end));
 [destruct q;reflexivity|exact (target_standard G P HM)|exact HL|exact HR| |].
 - eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact ER|exact HP].
 - pose proof (query_bound G P n a (Add h (Add c1 c2)) b HM NI BA (transitive G _ _ _ BC BN) BB) as BQ.
   eapply left_equality;[apply ArithmeticFactTransport.call_equal|exact BQ].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EB|exact tt]]]].
Defined.
Definition with_left G q P n a r b h i j z l aa bb xx yy s1 s2 c1
 (HM:derives G (conditions P)) (NI:derives G (Le n (old_standard_bound P)))
 (BN:derives G (Le (charge (Add h (Add i j)) z l) (normal_bound P)))
 (BA:derives G (Le a (sub_bound P))) (BB:derives G (Le b (sub_bound P)))
 (ER:derives G (Eq r (binary (tag q) aa bb))) (EB:derives G (Eq b (binary (tag q) xx yy)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n a h r))
 (HZ:derives G (Eq z (Succ (Add s1 s2))))
 (HC1:derives G (Le c1 (charge i s1 l))) (HL:derives G (output P n aa c1 xx))
 (HR:derives G (result P (next q n) bb yy j s2 l)) : derives G (result P n a b (Add h (Add i j)) z l).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S NI) as PNI;cbn [rename_formula rename_term] in PNI.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula rename_term] in PBA.
 pose proof (renaming _ _ Datatypes.S BB) as PBB;cbn [rename_formula rename_term] in PBB.
 pose proof (renaming _ _ Datatypes.S ER) as PER;cbn [rename_formula rename_term] in PER.
 rewrite binary_rename in PER.
 pose proof (renaming _ _ Datatypes.S EB) as PEB;cbn [rename_formula rename_term] in PEB.
 rewrite binary_rename in PEB.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite ArithmeticHeadPathProgram.fact_rename in PHP;cbn [rename_formula rename_term] in PHP.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;cbn [rename_formula rename_term] in PHZ.
 pose proof (renaming _ _ Datatypes.S HC1) as PHC1;cbn [rename_formula rename_term] in PHC1.
 pose proof (renaming _ _ Datatypes.S HL) as PHL;rewrite output_rename in PHL;cbn [rename_formula rename_term] in PHL.

 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite result_rename;cbn [rename_term].
 eapply (combine _ q (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PNI|apply under;exact PBN|apply under;exact PBA|apply under;exact PBB|apply under;exact PER|apply under;exact PEB|apply under;exact PHP|apply under;exact PHZ|apply under;exact PHC1|eapply and_left;apply here|apply under;exact PHL|].
 match goal with |-derives (?A::?C) _=>refine (eq_rect _ (fun F=>derives (A::C) F) (and_right _ _ _ (here C A)) _ _) end.
 unfold shift_term;rewrite next_rename;reflexivity.
Defined.
Definition results G q P n a r b h i j z l aa bb xx yy s1 s2
 (HM:derives G (conditions P)) (NI:derives G (Le n (old_standard_bound P)))
 (BN:derives G (Le (charge (Add h (Add i j)) z l) (normal_bound P)))
 (BA:derives G (Le a (sub_bound P))) (BB:derives G (Le b (sub_bound P)))
 (ER:derives G (Eq r (binary (tag q) aa bb))) (EB:derives G (Eq b (binary (tag q) xx yy)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n a h r))
 (HZ:derives G (Eq z (Succ (Add s1 s2))))
 (HL:derives G (result P n aa xx i s1 l)) (HR:derives G (result P (next q n) bb yy j s2 l)) : derives G (result P n a b (Add h (Add i j)) z l).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S NI) as PNI;cbn [rename_formula rename_term] in PNI.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula rename_term] in PBA.
 pose proof (renaming _ _ Datatypes.S BB) as PBB;cbn [rename_formula rename_term] in PBB.
 pose proof (renaming _ _ Datatypes.S ER) as PER;cbn [rename_formula rename_term] in PER.
 rewrite binary_rename in PER.
 pose proof (renaming _ _ Datatypes.S EB) as PEB;cbn [rename_formula rename_term] in PEB.
 rewrite binary_rename in PEB.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite ArithmeticHeadPathProgram.fact_rename in PHP;cbn [rename_formula rename_term] in PHP.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;cbn [rename_formula rename_term] in PHZ.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite result_rename,next_rename in PHR;cbn [rename_formula rename_term] in PHR.

 eapply ex_elim;[exact HL|].
 unfold shift_formula;rewrite result_rename;cbn [rename_term].
 eapply (with_left _ q (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PNI|apply under;exact PBN|apply under;exact PBA|apply under;exact PBB|apply under;exact PER|apply under;exact PEB|apply under;exact PHP|apply under;exact PHZ|eapply and_left;apply here|eapply and_right;apply here|apply under;exact PHR].
Defined.

End ArithmeticCountedStandardNodeCore.
