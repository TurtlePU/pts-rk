(** Derive the fixed common query bounds from actual source, substitution, structural-size and reducing-replacement facts. Witness counts remain explicit and transport preserves the original Standard relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax ArithmeticCountedReplacementOperations ArithmeticStandardSubstitutionBudget ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticHeadPathProgram.
Module ArithmeticCountedStandardBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax.ArithmeticCountedStandardSyntax ArithmeticStandardSubstitutionBudget.ArithmeticStandardSubstitutionBudget.

Definition normal_sub G P (HM:derives G (conditions P)) : derives G (Le (sub_bound P) (normal_bound P)).
Proof. eapply transitive;[apply extend_right|exact (field_capacity G P HM)]. Defined.
Definition normal_replacement G P (HM:derives G (conditions P)) : derives G (Le (replacement_bound P) (normal_bound P)).
Proof. eapply transitive;[apply extend_right|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (field_capacity G P HM)]]. Defined.
Definition normal_charge G P j s l (HM:derives G (conditions P))
 (HJ:derives G (Le j (old_standard_bound P))) (HS:derives G (Le s (nodes_bound P))) (HL:derives G (Le l (replacement_bound P))) :
 derives G (Le (charge j s l) (normal_bound P)).
Proof.
 eapply transitive;[exact (monotone G j s l (old_standard_bound P) (nodes_bound P) (replacement_bound P) HJ HS HL)|].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact (field_capacity G P HM)]].
Defined.
Definition normal_source G P (HM:derives G (conditions P)) : derives G (Le (old_standard_bound P) (normal_bound P)).
Proof. eapply transitive;[apply extend_right|eapply normal_charge;[exact HM|apply reflexive|apply reflexive|apply reflexive]]. Defined.
Definition source_index G P n t j s (HF:derives G (source P n t j s)) : derives G (Le n (old_standard_bound P)).
Proof. apply forget_successor,reflects;exact (field_bound G (old_standard_table P) (Succ (old_standard_bound P)) Context [Succ n;t;j;s] 0 HF). Defined.
Definition source_count G P n t j s (HF:derives G (source P n t j s)) : derives G (Le j (old_standard_bound P)).
Proof. apply reflects;exact (field_bound G (old_standard_table P) (Succ (old_standard_bound P)) Context [Succ n;t;j;s] 2 HF). Defined.
Definition sub_bound_field G P k v t u x (HF:derives G (substituted P k v t u)) : derives G (Le (nth x [k;v;t;u] Zero) (sub_bound P)).
Proof. apply reflects;exact (field_bound G (sub_table P) (Succ (sub_bound P)) Substitute [k;v;t;u] x HF). Defined.
Definition size_count G P t s (HF:derives G (size P t s)) : derives G (Le s (nodes_bound P)).
Proof. apply reflects;exact (field_bound G (nodes_table P) (Succ (nodes_bound P)) Context [t;s] 1 HF). Defined.
Definition budget G P n u v l t j s z (HM:derives G (conditions P)) (HV:derives G (replacement P n u v l))
 (HF:derives G (source P n t j s)) (HN:derives G (size P s z)) : derives G (Le (charge j z l) (normal_bound P)).
Proof. exact (normal_charge G P j z l HM (source_count G P n t j s HF) (size_count G P s z HN) (ArithmeticCountedReplacementOperations.count_bound G P n u v l HV)). Defined.
Definition query_bound G P n a c b (HM:derives G (conditions P)) (HN:derives G (Le n (old_standard_bound P)))
 (HA:derives G (Le a (sub_bound P))) (HC:derives G (Le c (normal_bound P))) (HB:derives G (Le b (sub_bound P))) :
 derives G (Le (ArithmeticStandardProgram.query n a c b) (standard_bound P)).
Proof. eapply ArithmeticStandardBounds.head_bound;[exact (standard_capacity G P HM)|
 eapply transitive;[exact HN|exact (normal_source G P HM)]|eapply transitive;[exact HA|exact (normal_sub G P HM)]|exact HC|
 eapply transitive;[exact HB|exact (normal_sub G P HM)]]. Defined.
Definition head_query_bound G P n a c b (HM:derives G (conditions P)) (HN:derives G (Le n (old_standard_bound P)))
 (HA:derives G (Le a (sub_bound P))) (HC:derives G (Le c (normal_bound P))) (HB:derives G (Le b (sub_bound P))) :
 derives G (Le (ArithmeticHeadPathProgram.query n a c b) (path_bound P)).
Proof. eapply ArithmeticStandardBounds.head_bound;[exact (path_capacity G P HM)|
 eapply transitive;[exact HN|exact (normal_source G P HM)]|eapply transitive;[exact HA|exact (normal_sub G P HM)]|exact HC|
 eapply transitive;[exact HB|exact (normal_sub G P HM)]]. Defined.
Definition charge_equal G j s l k t m (HJ:derives G (Eq j k)) (HS:derives G (Eq s t)) (HL:derives G (Eq l m)) : derives G (Eq (charge j s l) (charge k t m)).
Proof. apply addition;[exact HJ|apply multiplication;[exact HS|exact HL]]. Defined.
Definition output_change G P n a c b m x y (HN:derives G (Eq n m)) (HA:derives G (Eq a x)) (HB:derives G (Eq b y))
 (HF:derives G (output P n a c b)) : derives G (output P m x c y).
Proof. eapply ArithmeticStandardBounds.transport;[exact HN|exact HA|apply eq_reflexivity|exact HB|exact HF]. Defined.
Definition result_transport G P n a b j s l m x y k t v
 (HN:derives G (Eq n m)) (HA:derives G (Eq a x)) (HB:derives G (Eq b y))
 (HC:derives G (Le (charge j s l) (charge k t v))) (HF:derives G (result P n a b j s l)) : derives G (result P m x y k t v).
Proof.
 pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN.
 pose proof (renaming _ _ Datatypes.S HA) as PA;cbn [rename_formula] in PA.
 pose proof (renaming _ _ Datatypes.S HB) as PB;cbn [rename_formula] in PB.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula rename_term] in PC.
 eapply ex_elim;[exact HF|].
 unfold shift_formula;rewrite result_rename;cbn [rename_term].
 eapply result_intro.
 - eapply transitive;[eapply and_left;apply here|apply under;exact PC].
 - eapply output_change;[apply under;exact PN|apply under;exact PA|apply under;exact PB|eapply and_right;apply here].
Defined.

End ArithmeticCountedStandardBounds.
