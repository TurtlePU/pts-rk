(** An original old-context lookup has a bounded Shift independent of the
    final observation model. Recover that Shift by actual scope and uniqueness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax ArithmeticTypingShiftModels ArithmeticShiftModelRecovery ArithmeticTypedClassShift ArithmeticLookupScope ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticHereditaryNaturalitySetup.
Module ArithmeticTypedLookupShift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition recover G P Q J n C a U i A B
 (MP:derives G (conditions P)) (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (MJ:derives G (conditions J))
 (CB:derives G (Le (syntax_bound P) (ArithmeticTypingShiftSetup.src_bound Q)))
 (CN:derives G (Le (normal_bound P) (ArithmeticTypingShiftSetup.src_bound Q)))
 (CJ:derives G (Le (ArithmeticTypingShiftSetup.shift_bound Q) (syntax_bound J)))
 (HT:derives G (typing P n C a U))
 (HL:derives G (lookup P C i A))
 (HS:derives G (fact (syntax_table J) (Succ (syntax_bound J)) Shift [Zero;A;B])) : derives G
 (fact (ArithmeticTypingShiftSetup.shift_table Q) (Succ (ArithmeticTypingShiftSetup.shift_bound Q)) Shift [Zero;A;B]).
Proof.
 pose proof (ArithmeticTypedClassShift.source_typing G P Q n C a U MP MQ CB CN HT) as HTQ.
 eapply ArithmeticShiftModelRecovery.recover;
 [exact (ArithmeticTypingShiftSetup.lookup_original G Q MQ)|exact (ArithmeticTypingShiftSetup.shift_original G Q MQ)|
  exact (original_model G J MJ)|exact (ArithmeticTypingShiftSetup.shift_capacity G Q MQ)|exact CJ|apply zero| |exact HS].
 eapply ArithmeticLookupScope.scope_lookup;
 [exact (ArithmeticTypingShiftSetup.lookup_capacity G Q MQ)|exact (ArithmeticTypingShiftSetup.replacement_original G Q MQ)|
  exact (ArithmeticTypingShiftSetup.lookup_original G Q MQ)|exact (ArithmeticTypingShiftCarrier.typed_context G Q n C a U MQ HTQ)|].
 eapply ArithmeticModelCarrier.original_fact;
 [eapply transitive;[exact CB|exact (ArithmeticTypingShiftCarrier.source_replacement_bound G Q MQ)]|
  exact (original_model G P MP)|exact (ArithmeticTypingShiftSetup.replacement_original G Q MQ)|exact HL].
Defined.
Definition worker_input G P Q J V n C a U i A B
 (MP:derives G (conditions P)) (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (MJ:derives G (conditions J)) (MV:derives G (ArithmeticWorkerConstructionSetup.conditions V))
 (CB:derives G (Le (syntax_bound P) (ArithmeticTypingShiftSetup.src_bound Q)))
 (CN:derives G (Le (normal_bound P) (ArithmeticTypingShiftSetup.src_bound Q)))
 (CJ:derives G (Le (ArithmeticTypingShiftSetup.shift_bound Q) (syntax_bound J)))
 (CW:derives G (Le (ArithmeticTypingShiftSetup.shift_bound Q) (ArithmeticWorkerConstructionSyntax.range_bound V)))
 (CC:derives G (Le (ArithmeticTypingShiftSetup.shift_bound Q)
  (ArithmeticHereditaryNaturalitySetup.completion_bound (ArithmeticWorkerConstructionSetup.transport V))))
 (HT:derives G (typing P n C a U)) (HL:derives G (lookup P C i A))
 (HS:derives G (fact (syntax_table J) (Succ (syntax_bound J)) Shift [Zero;A;B])) : derives G
 (And (Le B (ArithmeticWorkerConstructionSyntax.range_bound V)) (ArithmeticWorkerConstructionSyntax.shifted V Zero A B)).
Proof.
 pose proof (recover G P Q J n C a U i A B MP MQ MJ CB CN CJ HT HL HS) as H.
 apply and_intro.
 - eapply transitive;[apply reflects;exact (field_bound G _ _ Shift [Zero;A;B] 2 H)|exact CW].
 - eapply ArithmeticModelCarrier.original_fact;[exact CC|exact (ArithmeticTypingShiftSetup.shift_original G Q MQ)|
    exact (ArithmeticHereditaryNaturalitySetup.completion_model G (ArithmeticWorkerConstructionSetup.transport V)
     (ArithmeticWorkerConstructionSetup.transport_conditions G V MV))|exact H].
Defined.
End ArithmeticTypedLookupShift.
Print Assumptions ArithmeticTypedLookupShift.recover.
Print Assumptions ArithmeticTypedLookupShift.worker_input.
