(** Construct the zero and successor typed entries using original lookups,
    old typed witnesses, and actual full-lift computations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedReplacementLift ArithmeticTypedLiftReplacement ArithmeticTypedClassRecovery ArithmeticTypedShiftLambda ArithmeticTypedLiftSetup ArithmeticTypedLiftFresh ArithmeticWorkerConstructionOperations ArithmeticHereditaryCarrier ArithmeticTypedDestinationCarriers ArithmeticTypedLookupShift ArithmeticTypingShiftModels ArithmeticShiftModelRecovery ArithmeticIteratedEnvironmentSetup ArithmeticHereditaryProgram ArithmeticHereditaryNormalSyntax ArithmeticTypedClassShift ArithmeticTypedEnvironmentCompletion ArithmeticTypedInsertion ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTypedLiftFrame ArithmeticTypedLiftOperations ArithmeticTypedLiftWitnesses ArithmeticTypedSourceRecovery ArithmeticTypedEnvironment.
Module ArithmeticTypedLiftCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedLiftSetup.ArithmeticTypedLiftSetup.
Import ArithmeticTypedEnvironmentCompletion.ArithmeticTypedEnvironmentCompletion.
Import ArithmeticTypedLiftFrame.ArithmeticTypedLiftFrame ArithmeticTypedLiftOperations.ArithmeticTypedLiftOperations.
Definition fresh G H r k C n D E A Anew Y U B
 (HF:derives G (frame H r k C n D E A Anew Y U))
 (HS:derives G (fact (syntax_table (new_source H)) (Succ (syntax_bound (new_source H))) Shift [Zero;A;B])) : derives G
 (output H r k C n D A Anew Y Zero B).
Proof.
 pose proof (models G H r k C n D E A Anew Y U HF) as HM.
 pose proof (typed_input G H k C A U B HM (declaration G H r k C n D E A Anew Y U HF) HS) as HInput.
 eapply (ArithmeticTypedLiftFresh.construct G (worker H) (target_transport H) (new_target H) (new_source H)
  r k (binary GExtend C A) n D E A Anew Y B);
 [exact (worker_model G H HM)|exact (target_transport_model G H HM)|exact (new_target_model G H HM)|
  exact (transport_cover G H HM)|exact (target_output_cover G H HM)|exact (target_output_normal_cover G H HM)|exact (target_worker_cover G H HM)|
  exact (environment_root G H r k C n D E A Anew Y U HF)|exact (target_extension G H r k C n D E A Anew Y U HF)|exact (replacement G H r k C n D E A Anew Y U HF)|exact (old_normal G H r k C n D E A Anew Y U HF)|exact (environment_shift G H r k C n D E A Anew Y U HF)|
  exact (and_left _ _ _ HInput)|exact (and_right _ _ _ HInput)].
Defined.
Definition successor G H r k C n D E A Anew Y U i V B
 (HF:derives G (frame H r k C n D E A Anew Y U))
 (HI:derives G (Le (Succ i) k)) (HL:derives G (lookup (new_source H) C i V))
 (HS:derives G (fact (syntax_table (new_source H)) (Succ (syntax_bound (new_source H))) Shift [Zero;V;B])) : derives G
 (output H r k C n D A Anew Y (Succ i) B).
Proof.
 pose proof (models G H r k C n D E A Anew Y U HF) as HM.
 pose proof (old_environment G H r k C n D E A Anew Y U HF) as HE.
 pose proof (ArithmeticTypedSourceRecovery.lookup_recover G (old_source H) (new_source H) k C i V
  (source_model G H HM) (new_source_model G H HM) (source_cover G H HM) (and_left _ _ _ HE) HI HL) as HOld.
 pose proof (ArithmeticTypedEnvironment.use G (old_source H) (old_target H) r k C n D E i V
  (and_right _ _ _ HE) HI HOld) as HW.
 pose proof (lookup_input G H k C A U i V B HM (declaration G H r k C n D E A Anew Y U HF) HOld HS) as HInput.
 eapply (ArithmeticTypedLiftWitnesses.construct G (old_source H) (source_transport H) (new_source H)
  (worker H) (target_transport H) (new_target H) r k C n D E V Y B (binary GExtend C A) (binary GExtend D Anew) i);
 [exact (source_model G H HM)|exact (source_transport_model G H HM)|exact (source_syntax_cover G H HM)|exact (source_normal_cover G H HM)|exact (new_source_model G H HM)|exact (source_output_cover G H HM)|exact (source_output_normal_cover G H HM)|exact (worker_model G H HM)|exact (target_transport_model G H HM)|exact (new_target_model G H HM)|exact (transport_cover G H HM)|exact (target_output_cover G H HM)|exact (target_output_normal_cover G H HM)|exact (target_worker_cover G H HM)|exact (target_syntax_cover G H HM)|exact (target_normal_cover G H HM)|exact (source_completion_cover G H HM)|
  exact (old_normal G H r k C n D E A Anew Y U HF)|exact (environment_shift G H r k C n D E A Anew Y U HF)|exact (environment_root G H r k C n D E A Anew Y U HF)|
  exact (and_left _ _ _ HInput)|exact (and_right _ _ _ HInput)|
  exact (and_left _ _ _ (target_extension G H r k C n D E A Anew Y U HF))|exact (and_left _ _ _ (source_extension G H r k C n D E A Anew Y U HF))|exact HW].
Defined.
End ArithmeticTypedLiftCases.
Print Assumptions ArithmeticTypedLiftCases.fresh.
Print Assumptions ArithmeticTypedLiftCases.successor.
