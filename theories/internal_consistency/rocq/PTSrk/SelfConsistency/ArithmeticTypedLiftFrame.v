(** A bounded-data frame for the full-lift construction. Its old environment
    and declaration computations are inputs; the lifted typed environment is not. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedReplacementLift ArithmeticTypedLiftReplacement ArithmeticTypedClassRecovery ArithmeticTypedShiftLambda ArithmeticTypedLiftSetup ArithmeticTypedLiftFresh ArithmeticWorkerConstructionOperations ArithmeticHereditaryCarrier ArithmeticTypedDestinationCarriers ArithmeticTypedLookupShift ArithmeticTypingShiftModels ArithmeticShiftModelRecovery ArithmeticIteratedEnvironmentSetup ArithmeticHereditaryProgram ArithmeticHereditaryNormalSyntax ArithmeticTypedClassShift ArithmeticTypedEnvironmentCompletion ArithmeticTypedInsertion ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax.
Module ArithmeticTypedLiftFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedLiftSetup.ArithmeticTypedLiftSetup.
Import ArithmeticTypedEnvironmentCompletion.ArithmeticTypedEnvironmentCompletion.
Definition frame H r k C n D E A Anew Y U:=And (conditions H) (And (complete (old_source H) (old_target H) r k C n D E) (And (typing (old_source H) k C A U) (And (replaced (old_target H) r n E A Anew) (And (ArithmeticTypedInsertion.extension (source_transport H) k C A) (And (ArithmeticTypedInsertion.extension (target_transport H) n D Anew) (And (ArithmeticIteratedEnvironmentSyntax.envshift (ArithmeticWorkerConstructionSetup.lifts (worker H)) E Y) (And (ArithmeticWorkerConstructionSyntax.rooted (worker H) n (ArithmeticLiftedEnvironmentSyntax.lifted Y)) (Eq Zero Zero)))))))).
Lemma frame_rename H r k C n D E A Anew Y U f : rename_formula f (frame H r k C n D E A Anew Y U)=frame (rename_parameters f H) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f E) (rename_term f A) (rename_term f Anew) (rename_term f Y) (rename_term f U).
Proof. unfold frame;cbn [rename_formula];rewrite conditions_rename,complete_rename,typing_rename,replaced_rename,
 !ArithmeticTypedInsertion.extension_rename,ArithmeticIteratedEnvironmentSyntax.envshift_rename,ArithmeticWorkerConstructionSyntax.rooted_rename,
 ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Definition models G H r k C n D E A Anew Y U (HF:derives G (frame H r k C n D E A Anew Y U)) : derives G (conditions H).
Proof. eapply and_left;exact HF. Defined.
Definition old_environment G H r k C n D E A Anew Y U (HF:derives G (frame H r k C n D E A Anew Y U)) : derives G (complete (old_source H) (old_target H) r k C n D E).
Proof. eapply and_left;eapply and_right;exact HF. Defined.
Definition declaration G H r k C n D E A Anew Y U (HF:derives G (frame H r k C n D E A Anew Y U)) : derives G (typing (old_source H) k C A U).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HF. Defined.
Definition replacement G H r k C n D E A Anew Y U (HF:derives G (frame H r k C n D E A Anew Y U)) : derives G (replaced (old_target H) r n E A Anew).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HF. Defined.
Definition source_extension G H r k C n D E A Anew Y U (HF:derives G (frame H r k C n D E A Anew Y U)) : derives G (ArithmeticTypedInsertion.extension (source_transport H) k C A).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HF. Defined.
Definition target_extension G H r k C n D E A Anew Y U (HF:derives G (frame H r k C n D E A Anew Y U)) : derives G (ArithmeticTypedInsertion.extension (target_transport H) n D Anew).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HF. Defined.
Definition environment_shift G H r k C n D E A Anew Y U (HF:derives G (frame H r k C n D E A Anew Y U)) : derives G (ArithmeticIteratedEnvironmentSyntax.envshift (ArithmeticWorkerConstructionSetup.lifts (worker H)) E Y).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HF. Defined.
Definition environment_root G H r k C n D E A Anew Y U (HF:derives G (frame H r k C n D E A Anew Y U)) : derives G (ArithmeticWorkerConstructionSyntax.rooted (worker H) n (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HF. Defined.
Definition old_normal G H r k C n D E A Anew Y U (HF:derives G (frame H r k C n D E A Anew Y U)) : derives G
 (ArithmeticWorkerConstructionSyntax.source_environment (worker H) n E).
Proof. eapply and_left;eapply and_right;eapply and_right;exact (old_environment G H r k C n D E A Anew Y U HF). Defined.
Definition old_scope G H r k C n D E A Anew Y U (HF:derives G (frame H r k C n D E A Anew Y U)) : derives G
 (scoped (old_target H) n k E).
Proof. eapply and_left;eapply and_right;exact (old_environment G H r k C n D E A Anew Y U HF). Defined.
Definition output H r k C n D A Anew Y i B:=witness (new_source H) (new_target H) r (Succ k) (binary GExtend C A)
 (Succ n) (binary GExtend D Anew) (ArithmeticLiftedEnvironmentSyntax.lifted Y) i B.
Lemma output_rename H r k C n D A Anew Y i B f : rename_formula f (output H r k C n D A Anew Y i B)=
 output (rename_parameters f H) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n)
 (rename_term f D) (rename_term f A) (rename_term f Anew) (rename_term f Y) (rename_term f i) (rename_term f B).
Proof. unfold output;rewrite witness_rename;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,
 ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Lemma output_subst H r k C n D A Anew Y i B f : subst_formula f (output H r k C n D A Anew Y i B)=
 output (subst_parameters f H) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n)
 (subst_term f D) (subst_term f A) (subst_term f Anew) (subst_term f Y) (subst_term f i) (subst_term f B).
Proof. unfold output;rewrite witness_subst;cbn [subst_term];rewrite !ArithmeticContextInsertionSyntax.binary_subst,
 ArithmeticLiftedEnvironmentSyntax.lifted_subst;reflexivity. Qed.
Definition index_equal G H r k C n D A Anew Y i B j (HI:derives G (Eq i j))
 (HW:derives G (output H r k C n D A Anew Y i B)) : derives G (output H r k C n D A Anew Y j B).
Proof.
 pose proof (eq_subst G i j (output (rename_parameters Datatypes.S H) (shift_term r) (shift_term k)
 (shift_term C) (shift_term n) (shift_term D) (shift_term A) (shift_term Anew) (shift_term Y) (Var 0) (shift_term B))) as HX.
 unfold inst in HX;rewrite !output_subst,!parameters_inst in HX;cbn [subst_term replace_zero] in HX;
 rewrite !instantiate_shift_term in HX;exact (HX HI HW).
Defined.
End ArithmeticTypedLiftFrame.
Print Assumptions ArithmeticTypedLiftFrame.index_equal.
