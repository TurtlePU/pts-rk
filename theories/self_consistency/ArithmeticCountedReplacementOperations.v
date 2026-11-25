(** Construct the zero-depth reducing replacement and derive both head-validity certificates, current scopes and the exact current Standard reduction. The current reduction is proved using base reduction plus offset transport and common-table inclusion; it is not an invariant premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedSubstitutionModels ArithmeticCountedReplacementSyntax ArithmeticHeadReplacementSyntax ArithmeticHeadSubstitutionSetup ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionStatic ArithmeticRawSubstitutionCarrier ArithmeticOffsetShiftBridge ArithmeticModelCarrier ArithmeticStandardOffset ArithmeticStandardBounds ArithmeticStandardProgram ArithmeticStandardOffsetSetup.
Module ArithmeticCountedReplacementOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticCountedSubstitutionModels.ArithmeticCountedSubstitutionModels ArithmeticCountedReplacementSyntax.ArithmeticCountedReplacementSyntax.

Definition original G P n u v l (HM:derives G (conditions P))
 (HU:derives G (base_scope P n u)) (HV:derives G (base_scope P n v))
 (HF:derives G (base_standard P n u l v)) : derives G (valid P n u v l).
Proof.
 pose proof (ArithmeticRawSubstitutionStatic.ready G (raw P) n u (raw_static G P HM) HU) as HR.
 pose proof (ArithmeticRawSubstitutionCarrier.source_to_scope G (ArithmeticRawSubstitutionStatic.specialize (raw P) n u) HR) as HC.
 eapply (introduce G P n u v l n u v Zero);[exact HM|].
 eapply point_intro;[exact HU|exact HV|exact HF| | | | |].
 - exact (ArithmeticOffsetShiftBridge.zero_fact G (ArithmeticRawSubstitutionSetup.coherence (raw P)) (raw_source_bound P) (raw_source_table P) n Zero u
   (raw_coherence G P HM) (raw_source_model G P HM) (ArithmeticRawSubstitutionStatic.offset_capacity G (raw P) (raw_static G P HM)) (ArithmeticOrderDeductions.zero G n) HU).
 - exact (ArithmeticOffsetShiftBridge.zero_fact G (ArithmeticRawSubstitutionSetup.coherence (raw P)) (raw_source_bound P) (raw_source_table P) n Zero v
   (raw_coherence G P HM) (raw_source_model G P HM) (ArithmeticRawSubstitutionStatic.offset_capacity G (raw P) (raw_static G P HM)) (ArithmeticOrderDeductions.zero G n) HV).
 - apply symmetry,arithmetic,addition_zero.
 - exact (ArithmeticModelCarrier.original_fact G (raw_source_bound P) (raw_scope_bound P) (raw_source_table P) (raw_scope_table P) Scope [n;u] HC (raw_source_model G P HM) (raw_scope_model G P HM) HU).
 - exact (ArithmeticModelCarrier.original_fact G (raw_source_bound P) (raw_scope_bound P) (raw_source_table P) (raw_scope_table P) Scope [n;v] HC (raw_source_model G P HM) (raw_scope_model G P HM) HV).
Defined.
Definition head_left G P n u v l (HM:derives G (conditions P)) (HV:derives G (valid P n u v l)) : derives G (ArithmeticHeadReplacementSyntax.valid (head_setup P) n u).
Proof.
 pose proof (push 4 (raw_offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 unfold valid in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite ArithmeticHeadReplacementSyntax.valid_rename,head_setup_rename;cbn [rename_term].
 eapply (ArithmeticHeadReplacementSyntax.introduce _ (head_setup (up_parameters 4 P)) (up 4 n) (up 4 u) (Var 3) (Var 2) (Var 0));
 [apply head_conditions;apply under;exact PM|eapply left_base;apply here|eapply left_offset;apply here|eapply depth;apply here|eapply left_scope;apply here].
Defined.
Definition scope_left G P n u v l (HV:derives G (valid P n u v l)) : derives G (current_scope P n u).
Proof.
 unfold valid in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite current_scope_rename;cbn [rename_term];eapply left_scope;apply here.
Defined.
Definition head_right G P n u v l (HM:derives G (conditions P)) (HV:derives G (valid P n u v l)) : derives G (ArithmeticHeadReplacementSyntax.valid (head_setup P) n v).
Proof.
 pose proof (push 4 (raw_offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 unfold valid in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite ArithmeticHeadReplacementSyntax.valid_rename,head_setup_rename;cbn [rename_term].
 eapply (ArithmeticHeadReplacementSyntax.introduce _ (head_setup (up_parameters 4 P)) (up 4 n) (up 4 v) (Var 3) (Var 1) (Var 0));
 [apply head_conditions;apply under;exact PM|eapply right_base;apply here|eapply right_offset;apply here|eapply depth;apply here|eapply right_scope;apply here].
Defined.
Definition scope_right G P n u v l (HV:derives G (valid P n u v l)) : derives G (current_scope P n v).
Proof.
 unfold valid in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite current_scope_rename;cbn [rename_term];eapply right_scope;apply here.
Defined.

Definition count_bound G P n u v l (HV:derives G (valid P n u v l)) : derives G (Le l (replacement_bound P)).
Proof.
 unfold valid in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;cbn [rename_formula].
 apply reflects.
 match goal with |-derives ?C _=>exact (field_bound C (ArithmeticStandardOffsetSetup.old_standard_table (offset_setup (up_parameters 4 P)))
 (Succ (replacement_bound (up_parameters 4 P))) Context [Var 3;Var 2;up 4 l;Var 1] 2 (base_path C (up_parameters 4 P) (up 4 n) (up 4 u) (up 4 v) (up 4 l) (Var 3) (Var 2) (Var 1) (Var 0) (here _ _))) end.
Defined.
Definition point_reduction G P n u v l n0 w z d (HM:derives G (conditions P))
 (HN:derives G (Le n (old_standard_bound P))) (HP:derives G (point P n u v l n0 w z d)) :
 derives G (ArithmeticStandardProgram.fact (standard_bound P) (standard_table P) n u l v).
Proof.
 eapply offset_standard_export;[exact HM|].
 eapply ArithmeticStandardBounds.transport;[apply symmetry;exact (context G P n u v l n0 w z d HP)|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|].
 eapply (ArithmeticStandardOffset.transport G (offset_setup P) n0 Zero d w l z u v);
 [exact (offset_conditions G P HM)|apply ArithmeticOrderDeductions.zero| |
 exact (scope_export G P n0 z HM (right_base G P n u v l n0 w z d HP))|
 exact (base_path G P n u v l n0 w z d HP)|
 exact (offset_export G P Zero d w u HM (left_offset G P n u v l n0 w z d HP))|
 exact (offset_export G P Zero d z v HM (right_offset G P n u v l n0 w z d HP))].
 eapply transitive;[exact (depth G P n u v l n0 w z d HP)|eapply transitive;[exact HN|exact (offset_depth_capacity G P HM)]].
Defined.
Definition reduction G P n u v l (HM:derives G (conditions P)) (HN:derives G (Le n (old_standard_bound P)))
 (HV:derives G (valid P n u v l)) : derives G (ArithmeticStandardProgram.fact (standard_bound P) (standard_table P) n u l v).
Proof.
 pose proof (push 4 (raw_offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (raw_offset_bound P) G _ HN) as PN;unfold raise in PN;cbn [rename_formula] in PN.
 unfold valid in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite ArithmeticStandardProgram.fact_rename;cbn [rename_term].
 eapply (point_reduction _ (up_parameters 4 P));[apply under;exact PM|apply under;exact PN|apply here].
Defined.

End ArithmeticCountedReplacementOperations.
