(** Advance both endpoints of the reducing replacement through the actual original binder Shift. Construct both next offset witnesses in the same models, derive their scopes and identify them with the supplied Shift outputs. The original reduction and its count are unchanged. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedSubstitutionModels ArithmeticCountedReplacementSyntax ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionStatic ArithmeticRawSubstitutionNodes ArithmeticShiftFunctionality ArithmeticOffsetShiftTotality ArithmeticOffsetShiftOutputSyntax.
Module ArithmeticCountedReplacementSuccessor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticCountedSubstitutionModels.ArithmeticCountedSubstitutionModels ArithmeticCountedReplacementSyntax.ArithmeticCountedReplacementSyntax.

Definition advance_one G P n n0 w d u v x (HM:derives G (conditions P))
 (HN:derives G (Le (Succ n) (raw_source_bound P))) (HB:derives G (base_scope P n0 w))
 (HO:derives G (offset P d w u)) (HS:derives G (current_scope P n u))
 (HF:derives G (fact (sub_table P) (Succ (sub_bound P)) Shift [Zero;u;v]))
 (HX:derives G (offset P (Succ d) w x)) : derives G (And (offset P (Succ d) w v) (current_scope P (Succ n) v)).
Proof.
 pose proof (ArithmeticRawSubstitutionStatic.ready G (raw P) n0 w (raw_static G P HM) HB) as HQ.
 pose proof (ArithmeticRawSubstitutionNodes.target_shift G (ArithmeticRawSubstitutionStatic.specialize (raw P) n0 w) d u x HQ HO HX) as HT.
 pose proof (ArithmeticShiftFunctionality.shift_unique G (sub_bound P) (sub_table P) Zero u x v (sub_model G P HM) HT HF) as HE.
 pose proof (ArithmeticRawSubstitutionNodes.successor_scope G (ArithmeticRawSubstitutionStatic.specialize (raw P) n0 w) n d u x HQ HN HS HO HX) as HC.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact HX];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact HC];split;[apply eq_reflexivity|split;[exact HE|exact tt]].
Defined.
Definition next_offset G P n n0 w d (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (raw_source_bound P)))
 (HB:derives G (base_scope P n0 w)) (HD:derives G (Le d n)) :
 derives G (ArithmeticOffsetShiftOutputSyntax.certificate (raw_offset_bound P) (raw_offset_table P) (Succ d) n0 Zero w).
Proof.
 eapply ArithmeticOffsetShiftTotality.shift_total;
 [exact (raw_source_model G P HM)|exact (raw_offset_original G P HM)|exact (raw_offset_model G P HM)|
 exact (ArithmeticRawSubstitutionStatic.offset_capacity G (raw P) (raw_static G P HM))| |
 apply ArithmeticOrderDeductions.zero|exact HB].
 eapply transitive;[apply successor_monotone;exact HD|exact HN].
Defined.
Definition with_both G P n u v l n0 w z d u1 v1 x y (HM:derives G (conditions P))
 (HN:derives G (Le (Succ n) (raw_source_bound P))) (HP:derives G (point P n u v l n0 w z d))
 (HU:derives G (fact (sub_table P) (Succ (sub_bound P)) Shift [Zero;u;u1]))
 (HV:derives G (fact (sub_table P) (Succ (sub_bound P)) Shift [Zero;v;v1]))
 (HL:derives G (offset P (Succ d) w x)) (HR:derives G (offset P (Succ d) z y)) : derives G (valid P (Succ n) u1 v1 l).
Proof.
 pose proof (advance_one G P n n0 w d u u1 x HM HN (left_base G P n u v l n0 w z d HP)
 (left_offset G P n u v l n0 w z d HP) (left_scope G P n u v l n0 w z d HP) HU HL) as LEFT.
 pose proof (advance_one G P n n0 z d v v1 y HM HN (right_base G P n u v l n0 w z d HP)
 (right_offset G P n u v l n0 w z d HP) (right_scope G P n u v l n0 w z d HP) HV HR) as RIGHT.
 eapply (introduce G P (Succ n) u1 v1 l n0 w z (Succ d));[exact HM|].
 eapply point_intro;
 [exact (left_base G P n u v l n0 w z d HP)|exact (right_base G P n u v l n0 w z d HP)|exact (base_path G P n u v l n0 w z d HP)|
 eapply and_left;exact LEFT|eapply and_left;exact RIGHT| |eapply and_right;exact LEFT|eapply and_right;exact RIGHT].
 eapply transitivity;[apply successor;exact (context G P n u v l n0 w z d HP)|apply symmetry,arithmetic,addition_successor].
Defined.
Definition with_left G P n u v l n0 w z d u1 v1 x

 (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (raw_source_bound P)))
 (HP:derives G (point P n u v l n0 w z d))
 (HU:derives G (fact (sub_table P) (Succ (sub_bound P)) Shift [Zero;u;u1]))
 (HV:derives G (fact (sub_table P) (Succ (sub_bound P)) Shift [Zero;v;v1]))
 (HL:derives G (offset P (Succ d) w x)) : derives G (valid P (Succ n) u1 v1 l).
Proof.
 pose proof (next_offset G P n n0 z d HM HN (right_base G P n u v l n0 w z d HP) (depth G P n u v l n0 w z d HP)) as D.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (renaming _ _ Datatypes.S HN) as PHN;cbn [rename_formula] in PHN;cbn [rename_term map] in PHN.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;cbn [rename_formula] in PHP;rewrite point_rename in PHP;cbn [rename_term map] in PHP.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;cbn [rename_formula] in PHU;rewrite fact_rename in PHU;cbn [rename_term map] in PHU.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;cbn [rename_formula] in PHV;rewrite fact_rename in PHV;cbn [rename_term map] in PHV.
 pose proof (renaming _ _ Datatypes.S HL) as PHL;cbn [rename_formula] in PHL;rewrite offset_rename in PHL;cbn [rename_term map] in PHL.

 unfold ArithmeticOffsetShiftOutputSyntax.certificate in D;eapply ex_elim;[exact D|].
 unfold shift_formula;rewrite valid_rename;cbn [rename_term].
 eapply (with_both _ (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PHN|apply under;exact PHP|apply under;exact PHU|apply under;exact PHV|apply under;exact PHL|eapply and_right;eapply and_right;apply here].
Defined.
Definition from_point G P n u v l n0 w z d u1 v1

 (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (raw_source_bound P)))
 (HP:derives G (point P n u v l n0 w z d))
 (HU:derives G (fact (sub_table P) (Succ (sub_bound P)) Shift [Zero;u;u1]))
 (HV:derives G (fact (sub_table P) (Succ (sub_bound P)) Shift [Zero;v;v1])) : derives G (valid P (Succ n) u1 v1 l).
Proof.
 pose proof (next_offset G P n n0 w d HM HN (left_base G P n u v l n0 w z d HP) (depth G P n u v l n0 w z d HP)) as D.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (renaming _ _ Datatypes.S HN) as PHN;cbn [rename_formula] in PHN;cbn [rename_term map] in PHN.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;cbn [rename_formula] in PHP;rewrite point_rename in PHP;cbn [rename_term map] in PHP.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;cbn [rename_formula] in PHU;rewrite fact_rename in PHU;cbn [rename_term map] in PHU.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;cbn [rename_formula] in PHV;rewrite fact_rename in PHV;cbn [rename_term map] in PHV.

 unfold ArithmeticOffsetShiftOutputSyntax.certificate in D;eapply ex_elim;[exact D|].
 unfold shift_formula;rewrite valid_rename;cbn [rename_term].
 eapply (with_left _ (rename_parameters Datatypes.S P));[apply under;exact PHM|apply under;exact PHN|apply under;exact PHP|apply under;exact PHU|apply under;exact PHV|eapply and_right;eapply and_right;apply here].
Defined.
Definition successor G P n u v l u1 v1 (HM:derives G (conditions P)) (HN:derives G (Le (Succ n) (raw_source_bound P)))
 (HP:derives G (valid P n u v l))
 (HU:derives G (fact (sub_table P) (Succ (sub_bound P)) Shift [Zero;u;u1]))
 (HV:derives G (fact (sub_table P) (Succ (sub_bound P)) Shift [Zero;v;v1])) : derives G (valid P (Succ n) u1 v1 l).
Proof.
 pose proof (push 4 (raw_offset_bound P) G _ HM) as PHM;unfold raise in PHM;cbn [rename_formula] in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (push 4 (raw_offset_bound P) G _ HN) as PHN;unfold raise in PHN;cbn [rename_formula] in PHN;cbn [rename_term map] in PHN.
 pose proof (push 4 (raw_offset_bound P) G _ HU) as PHU;unfold raise in PHU;cbn [rename_formula] in PHU;rewrite fact_rename in PHU;cbn [rename_term map] in PHU.
 pose proof (push 4 (raw_offset_bound P) G _ HV) as PHV;unfold raise in PHV;cbn [rename_formula] in PHV;rewrite fact_rename in PHV;cbn [rename_term map] in PHV.

 unfold valid in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;rewrite valid_rename;cbn [rename_term].
 eapply (from_point _ (up_parameters 4 P));[apply under;exact PHM|apply under;exact PHN|apply here|apply under;exact PHU|apply under;exact PHV].
Defined.

End ArithmeticCountedReplacementSuccessor.
