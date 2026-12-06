(** The constructed full binder lift is scoped, normal, typed at every
    source lookup, and complete for every in-range source index. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedReplacementLift ArithmeticTypedLiftReplacement ArithmeticTypedClassRecovery ArithmeticTypedShiftLambda ArithmeticTypedLiftSetup ArithmeticTypedLiftFresh ArithmeticWorkerConstructionOperations ArithmeticHereditaryCarrier ArithmeticTypedDestinationCarriers ArithmeticTypedLookupShift ArithmeticTypingShiftModels ArithmeticShiftModelRecovery ArithmeticIteratedEnvironmentSetup ArithmeticHereditaryProgram ArithmeticHereditaryNormalSyntax ArithmeticTypedClassShift ArithmeticTypedEnvironmentCompletion ArithmeticTypedInsertion ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTypedLiftFrame ArithmeticTypedLiftOperations ArithmeticTypedLiftWitnesses ArithmeticTypedSourceRecovery ArithmeticTypedEnvironment ArithmeticTypedLiftCases ArithmeticLookupViews ArithmeticSuccessorDeductions ArithmeticTypedLiftAllEntries ArithmeticNormalEnvironmentConstructors ArithmeticAdditionCancellation ArithmeticTypedEnvironmentLift.
Module ArithmeticTypedLiftEnvironment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedLiftSetup.ArithmeticTypedLiftSetup.
Import ArithmeticTypedEnvironmentCompletion.ArithmeticTypedEnvironmentCompletion.
Import ArithmeticTypedLiftFrame.ArithmeticTypedLiftFrame ArithmeticTypedLiftOperations.ArithmeticTypedLiftOperations.
Import ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Definition normal G H r k C n D E A Anew Y U
 (HF:derives G (frame H r k C n D E A Anew Y U)) : derives G
 (ArithmeticHereditaryNormalSyntax.environment (new_target H) (Succ n) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof.
 pose proof (models G H r k C n D E A Anew Y U HF) as HM.
 pose proof (new_target_model G H HM) as MK.
 eapply ArithmeticNormalEnvironmentConstructors.lifted_normal;
 [exact (original_model G (new_target H) MK)|exact (normal_model G (new_target H) MK)|
  exact (entry_model G (new_target H) MK)|exact (ArithmeticHereditaryNormalSetup.worker_model G (new_target H) MK)|
  exact (capacities G (new_target H) MK)| | | |].
 - eapply transitive;[|apply extend_right].
   eapply transitive;[apply reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] 0 (old_scope G H r k C n D E A Anew Y U HF))|exact (old_worker_cover G H HM)].
 - eapply transitive;[exact (ArithmeticWorkerConstructionOperations.state_bound G (worker H) n (ArithmeticLiftedEnvironmentSyntax.lifted Y)
    (worker_model G H HM) (environment_root G H r k C n D E A Anew Y U HF))|exact (range_cover G H HM)].
 - exact (normal_environment G H n E HM (old_normal G H r k C n D E A Anew Y U HF)).
 - exact (lift_fact G H ArithmeticHereditaryProgram.EnvShift [E;Y] HM (environment_shift G H r k C n D E A Anew Y U HF)).
Defined.
Definition environment G H r k C n D E A Anew Y U
 (HF:derives G (frame H r k C n D E A Anew Y U))
 (HS:derives G (ArithmeticIteratedEnvironmentSyntax.scoped (ArithmeticWorkerConstructionSetup.lifts (worker H))
  (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y))) : derives G
 (ArithmeticTypedEnvironmentSyntax.environment (new_source H) (new_target H) r (Succ k) (binary GExtend C A)
  (Succ n) (binary GExtend D Anew) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof.
 apply and_intro;[exact (lift_fact G H ArithmeticHereditaryProgram.EnvScope
  [Succ n;Succ k;ArithmeticLiftedEnvironmentSyntax.lifted Y] (models G H r k C n D E A Anew Y U HF) HS)|].
 apply and_intro;[exact (normal G H r k C n D E A Anew Y U HF)|exact (ArithmeticTypedLiftAllEntries.construct G H r k C n D E A Anew Y U HF)].
Defined.
Definition complete G H r k C n D E A Anew Y U
 (HF:derives G (frame H r k C n D E A Anew Y U))
 (HS:derives G (ArithmeticIteratedEnvironmentSyntax.scoped (ArithmeticWorkerConstructionSetup.lifts (worker H))
  (Succ n) (Succ k) (ArithmeticLiftedEnvironmentSyntax.lifted Y))) : derives G
 (ArithmeticTypedEnvironmentCompletion.complete (new_source H) (new_target H) r (Succ k) (binary GExtend C A)
  (Succ n) (binary GExtend D Anew) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof.
 pose proof (models G H r k C n D E A Anew Y U HF) as HM.
 eapply ArithmeticTypedEnvironmentCompletion.from_context;
 [exact (new_source_model G H HM)|exact (ArithmeticTypingShiftSetup.context_original G (source_transport H) (source_transport_model G H HM))|
  exact (coverage_cover G H HM)|eapply and_left;eapply and_right;exact (source_extension G H r k C n D E A Anew Y U HF)|
  exact (environment G H r k C n D E A Anew Y U HF HS)].
Defined.
End ArithmeticTypedLiftEnvironment.
Print Assumptions ArithmeticTypedLiftEnvironment.complete.
