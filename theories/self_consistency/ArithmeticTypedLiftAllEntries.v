(** Every original lookup in the extended source context obtains an actual
    typed full-lift witness. The original zero/successor view is exhaustive. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedReplacementLift ArithmeticTypedLiftReplacement ArithmeticTypedClassRecovery ArithmeticTypedShiftLambda ArithmeticTypedLiftSetup ArithmeticTypedLiftFresh ArithmeticWorkerConstructionOperations ArithmeticHereditaryCarrier ArithmeticTypedDestinationCarriers ArithmeticTypedLookupShift ArithmeticTypingShiftModels ArithmeticShiftModelRecovery ArithmeticIteratedEnvironmentSetup ArithmeticHereditaryProgram ArithmeticHereditaryNormalSyntax ArithmeticTypedClassShift ArithmeticTypedEnvironmentCompletion ArithmeticTypedInsertion ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTypedLiftFrame ArithmeticTypedLiftOperations ArithmeticTypedLiftWitnesses ArithmeticTypedSourceRecovery ArithmeticTypedEnvironment ArithmeticTypedLiftCases ArithmeticLookupViews ArithmeticSuccessorDeductions.
Module ArithmeticTypedLiftAllEntries.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedLiftSetup.ArithmeticTypedLiftSetup.
Import ArithmeticTypedEnvironmentCompletion.ArithmeticTypedEnvironmentCompletion.
Import ArithmeticTypedLiftFrame.ArithmeticTypedLiftFrame ArithmeticTypedLiftOperations.ArithmeticTypedLiftOperations.
Definition from_lookup G H r k C n D E A Anew Y U i B
 (HF:derives G (frame H r k C n D E A Anew Y U))
 (HI:derives G (Le (Succ i) (Succ k)))
 (HL:derives G (lookup (new_source H) (binary GExtend C A) i B)) : derives G
 (output H r k C n D A Anew Y i B).
Proof.
 pose proof (models G H r k C n D E A Anew Y U HF) as HM.
 pose proof (push 2 (syntax_bound (new_source H)) G _ HF) as PHF;unfold raise in PHF;rewrite frame_rename in PHF.
 pose proof (push 2 (syntax_bound (new_source H)) G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula rename_term] in PHI.
 eapply or_elim;[exact (ArithmeticLookupViews.lookup_view G _ _ C A i B
  (original_model G (new_source H) (new_source_model G H HM)) HL)| |].
 - eapply index_equal;[apply symmetry;eapply and_left;apply here|].
   eapply ArithmeticTypedLiftCases.fresh;[apply under;exact HF|eapply and_right;apply here].
 - eapply eliminate;[|apply here].
   unfold raise;rewrite output_rename.
   eapply index_equal;[apply symmetry;eapply and_left;apply here|].
   eapply (ArithmeticTypedLiftCases.successor _ (up_parameters 2 H));
   [apply under;refine (weaken _ _ _ _ PHF);apply context_inclusion;intros Z HZ;right;exact HZ| |eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
   apply reflects;eapply left_equality;
   [apply ArithmeticEquality.successor;eapply and_left;apply here|apply under;refine (weaken _ _ _ _ PHI);apply context_inclusion;intros Z HZ;right;exact HZ].
Defined.
Definition construct G H r k C n D E A Anew Y U
 (HF:derives G (frame H r k C n D E A Anew Y U)) : derives G
 (entries (new_source H) (new_target H) r (Succ k) (binary GExtend C A)
  (Succ n) (binary GExtend D Anew) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof.
 pose proof (push 2 (syntax_bound (new_source H)) G _ HF) as PHF;unfold raise in PHF;rewrite frame_rename in PHF.
 unfold entries;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (from_lookup _ (up_parameters 2 H));[relax PHF|apply under,here|apply here].
Defined.
End ArithmeticTypedLiftAllEntries.
Print Assumptions ArithmeticTypedLiftAllEntries.construct.
