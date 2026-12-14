(** Derived model inclusions and small input shifts for typed binder lifting. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedReplacementLift ArithmeticTypedLiftReplacement ArithmeticTypedClassRecovery ArithmeticTypedShiftLambda ArithmeticTypedLiftSetup ArithmeticTypedLiftFresh ArithmeticWorkerConstructionOperations ArithmeticHereditaryCarrier ArithmeticTypedDestinationCarriers ArithmeticTypedLookupShift ArithmeticTypingShiftModels ArithmeticShiftModelRecovery ArithmeticIteratedEnvironmentSetup ArithmeticHereditaryProgram ArithmeticHereditaryNormalSyntax ArithmeticTypedClassShift.
Module ArithmeticTypedLiftOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedLiftSetup.ArithmeticTypedLiftSetup.
Definition old_target_model G H (HM:derives G (conditions H)) : derives G
 (ArithmeticHereditaryNormalSetup.conditions (old_target H)).
Proof. exact (ArithmeticWorkerConstructionSetup.source_conditions G (worker H) (worker_model G H HM)). Defined.
Definition source_cover G H (HM:derives G (conditions H)) : derives G
 (Le (syntax_bound (old_source H)) (syntax_bound (new_source H))).
Proof. eapply transitive;[exact (source_syntax_cover G H HM)|].
 eapply transitive;[exact (ArithmeticTypingShiftCarrier.source_target_bound G (source_transport H) (source_transport_model G H HM))|exact (source_output_cover G H HM)]. Defined.
Definition shift_cover G H (HM:derives G (conditions H)) : derives G
 (Le (ArithmeticTypingShiftSetup.shift_bound (source_transport H)) (syntax_bound (new_source H))).
Proof. eapply transitive;[exact (ArithmeticTypingShiftCarrier.shift_target_bound G (source_transport H) (source_transport_model G H HM))|exact (source_output_cover G H HM)]. Defined.
Definition input_completion_cover G H (HM:derives G (conditions H)) : derives G
 (Le (ArithmeticTypingShiftSetup.shift_bound (source_transport H))
  (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport (worker H)))).
Proof. eapply transitive;[exact (input_cover G H HM)|exact (ArithmeticTypedLiftFresh.range_completion G (worker H) (worker_model G H HM))]. Defined.
Definition target_completion_cover G H (HM:derives G (conditions H)) : derives G
 (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport (worker H)))
  (syntax_bound (new_target H))).
Proof. exact (ArithmeticTypedLiftReplacement.syntax_cover G (worker H) (target_transport H) (new_target H)
 (target_transport_model G H HM) (transport_cover G H HM) (target_output_cover G H HM)). Defined.
Definition old_syntax_cover G H (HM:derives G (conditions H)) : derives G
 (Le (syntax_bound (old_target H)) (syntax_bound (new_target H))).
Proof. eapply transitive;[exact (ArithmeticWorkerConstructionSetup.source_syntax_include G (worker H) (worker_model G H HM))|].
 eapply transitive;[exact (ArithmeticWorkerConstructionOperations.completion_include G (worker H) (worker_model G H HM))|exact (target_completion_cover G H HM)]. Defined.
Definition old_normal_cover G H (HM:derives G (conditions H)) : derives G
 (Le (normal_bound (old_target H)) (normal_bound (new_target H))).
Proof. eapply transitive;[exact (target_normal_cover G H HM)|].
 eapply transitive;[exact (ArithmeticTypingShiftCarrier.source_auxiliary_bound G (target_transport H) (target_transport_model G H HM))|exact (target_output_normal_cover G H HM)]. Defined.
Definition range_cover G H (HM:derives G (conditions H)) : derives G
 (Le (ArithmeticWorkerConstructionSyntax.range_bound (worker H)) (worker_bound (new_target H))).
Proof. eapply transitive;[exact (ArithmeticWorkerConstructionSetup.destination_cover G (worker H) (worker_model G H HM))|exact (target_worker_cover G H HM)]. Defined.
Definition old_worker_cover G H (HM:derives G (conditions H)) : derives G
 (Le (worker_bound (old_target H)) (worker_bound (new_target H))).
Proof. eapply transitive;[exact (ArithmeticWorkerConstructionOperations.source_worker_cover G (worker H) (worker_model G H HM))|exact (range_cover G H HM)]. Defined.
Definition worker_fact G H op xs (HM:derives G (conditions H))
 (HF:derives G (fact (ArithmeticWorkerConstructionSetup.destination_table (worker H))
  (Succ (ArithmeticWorkerConstructionSetup.destination_bound (worker H))) (ArithmeticHereditaryProgram.slot op) xs)) : derives G
 (fact (worker_table (new_target H)) (Succ (worker_bound (new_target H))) (ArithmeticHereditaryProgram.slot op) xs).
Proof. eapply ArithmeticHereditaryCarrier.two_model_fact;
 [exact (target_worker_cover G H HM)|exact (target_completion_cover G H HM)|
  exact (ArithmeticHereditaryNaturalitySetup.completion_model G (ArithmeticWorkerConstructionSetup.transport (worker H))
   (ArithmeticWorkerConstructionSetup.transport_conditions G (worker H) (worker_model G H HM)))|
  exact (original_model G (new_target H) (new_target_model G H HM))|
  exact (ArithmeticWorkerConstructionSetup.destination_model G (worker H) (worker_model G H HM))|
  exact (ArithmeticHereditaryNormalSetup.worker_model G (new_target H) (new_target_model G H HM))|exact HF]. Defined.
Definition lift_fact G H op xs (HM:derives G (conditions H))
 (HF:derives G (fact (ArithmeticIteratedEnvironmentSetup.target_table (ArithmeticWorkerConstructionSetup.lifts (worker H)))
  (Succ (ArithmeticIteratedEnvironmentSetup.target_bound (ArithmeticWorkerConstructionSetup.lifts (worker H)))) (ArithmeticHereditaryProgram.slot op) xs)) : derives G
 (fact (worker_table (new_target H)) (Succ (worker_bound (new_target H))) (ArithmeticHereditaryProgram.slot op) xs).
Proof. eapply worker_fact;[exact HM|].
 exact (ArithmeticWorkerConstructionOperations.export_destination G (worker H) op xs (worker_model G H HM)
  (ArithmeticWorkerConstructionOperations.export_lift G (worker H) op xs (worker_model G H HM) HF)). Defined.
Definition normal_environment G H n E (HM:derives G (conditions H))
 (HE:derives G (ArithmeticHereditaryNormalSyntax.environment (old_target H) n E)) : derives G
 (ArithmeticHereditaryNormalSyntax.environment (new_target H) n E).
Proof. exact (ArithmeticTypedDestinationCarriers.normal_environment G (old_target H) (new_target H) n E
 (old_target_model G H HM) (new_target_model G H HM) (old_syntax_cover G H HM) (old_normal_cover G H HM) (entry_cover G H HM) HE). Defined.
Definition typed_input G H n C A U B (HM:derives G (conditions H))
 (HT:derives G (typing (old_source H) n C A U))
 (HS:derives G (fact (syntax_table (new_source H)) (Succ (syntax_bound (new_source H))) Shift [Zero;A;B])) : derives G
 (And (Le B (ArithmeticWorkerConstructionSyntax.range_bound (worker H))) (ArithmeticWorkerConstructionSyntax.shifted (worker H) Zero A B)).
Proof.
 pose proof (source_transport_model G H HM) as MQ.
 pose proof (ArithmeticTypedClassShift.source_typing G (old_source H) (source_transport H) n C A U
  (source_model G H HM) MQ (source_syntax_cover G H HM) (source_normal_cover G H HM) HT) as HTQ.
 assert (HShift:derives G (fact (ArithmeticTypingShiftSetup.shift_table (source_transport H))
  (Succ (ArithmeticTypingShiftSetup.shift_bound (source_transport H))) Shift [Zero;A;B])).
 { eapply ArithmeticShiftModelRecovery.recover;
  [exact (ArithmeticTypingShiftSetup.replacement_original G (source_transport H) MQ)|
   exact (ArithmeticTypingShiftSetup.shift_original G (source_transport H) MQ)|
   exact (original_model G (new_source H) (new_source_model G H HM))|
   exact (ArithmeticTypingShiftModels.replacement_shift_capacity G (source_transport H) MQ)|
   exact (shift_cover G H HM)|apply zero|exact (ArithmeticTypingShiftCarrier.typed_subject G (source_transport H) n C A U MQ HTQ)|exact HS]. }
 apply and_intro.
 - eapply transitive;[apply reflects;exact (field_bound G _ _ Shift [Zero;A;B] 2 HShift)|exact (input_cover G H HM)].
 - eapply ArithmeticModelCarrier.original_fact;
   [exact (input_completion_cover G H HM)|exact (ArithmeticTypingShiftSetup.shift_original G (source_transport H) MQ)|
    exact (ArithmeticHereditaryNaturalitySetup.completion_model G (ArithmeticWorkerConstructionSetup.transport (worker H))
     (ArithmeticWorkerConstructionSetup.transport_conditions G (worker H) (worker_model G H HM)))|exact HShift].
Defined.
Definition lookup_input G H n C a U i A B (HM:derives G (conditions H))
 (HT:derives G (typing (old_source H) n C a U)) (HL:derives G (lookup (old_source H) C i A))
 (HS:derives G (fact (syntax_table (new_source H)) (Succ (syntax_bound (new_source H))) Shift [Zero;A;B])) : derives G
 (And (Le B (ArithmeticWorkerConstructionSyntax.range_bound (worker H))) (ArithmeticWorkerConstructionSyntax.shifted (worker H) Zero A B)).
Proof. exact (ArithmeticTypedLookupShift.worker_input G (old_source H) (source_transport H) (new_source H) (worker H)
 n C a U i A B (source_model G H HM) (source_transport_model G H HM) (new_source_model G H HM) (worker_model G H HM)
 (source_syntax_cover G H HM) (source_normal_cover G H HM) (shift_cover G H HM) (input_cover G H HM)
 (input_completion_cover G H HM) HT HL HS). Defined.
End ArithmeticTypedLiftOperations.
Print Assumptions ArithmeticTypedLiftOperations.typed_input.
Print Assumptions ArithmeticTypedLiftOperations.lookup_input.
