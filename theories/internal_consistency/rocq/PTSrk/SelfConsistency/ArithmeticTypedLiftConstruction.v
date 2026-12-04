(** End-to-end construction of a completed typed full binder lift. The two
    context extensions, lifted environment, lookups and typed entries are all
    conclusions of the old environment and declaration computation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedReplacementLift ArithmeticTypedLiftReplacement ArithmeticTypedClassRecovery ArithmeticTypedShiftLambda ArithmeticTypedLiftSetup ArithmeticTypedLiftFresh ArithmeticWorkerConstructionOperations ArithmeticHereditaryCarrier ArithmeticTypedDestinationCarriers ArithmeticTypedLookupShift ArithmeticTypingShiftModels ArithmeticShiftModelRecovery ArithmeticIteratedEnvironmentSetup ArithmeticHereditaryProgram ArithmeticHereditaryNormalSyntax ArithmeticTypedClassShift ArithmeticTypedEnvironmentCompletion ArithmeticTypedInsertion ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticTypedLiftFrame ArithmeticTypedLiftOperations ArithmeticTypedLiftWitnesses ArithmeticTypedSourceRecovery ArithmeticTypedEnvironment ArithmeticTypedLiftCases ArithmeticLookupViews ArithmeticSuccessorDeductions ArithmeticTypedLiftAllEntries ArithmeticNormalEnvironmentConstructors ArithmeticAdditionCancellation ArithmeticTypedEnvironmentLift ArithmeticTypedLiftEnvironment ArithmeticHereditaryNormal ArithmeticDigitSubstitution ArithmeticArgumentPruning.
Module ArithmeticTypedLiftConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedLiftSetup.ArithmeticTypedLiftSetup.
Import ArithmeticTypedEnvironmentCompletion.ArithmeticTypedEnvironmentCompletion.
Import ArithmeticTypedLiftFrame.ArithmeticTypedLiftFrame ArithmeticTypedLiftOperations.ArithmeticTypedLiftOperations.
Import ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticArgumentPruning.ArithmeticArgumentPruning.
Definition source_insert G H k C A a av (HM:derives G (conditions H))
 (HT:derives G (typing (old_source H) k C A (unary TSort a)))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal (old_source H) k A))
 (HN:derives G (fact (syntax_table (old_source H)) (Succ (syntax_bound (old_source H))) Natural [a;av])) : derives G
 (ArithmeticTypedInsertion.extension (source_transport H) k C A).
Proof.
 pose proof (source_model G H HM) as MP;pose proof (source_transport_model G H HM) as MS.
 eapply ArithmeticTypedInsertion.construct;[exact MS| | |].
 - exact (ArithmeticTypedClassShift.source_typing G (old_source H) (source_transport H) k C A (unary TSort a)
    MP MS (source_syntax_cover G H HM) (source_normal_cover G H HM) HT).
 - exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal [k;A]
    (source_normal_cover G H HM) (source_syntax_cover G H HM) (original_model G (old_source H) MP)
    (ArithmeticTypingShiftSetup.source_original G (source_transport H) MS) (normal_model G (old_source H) MP)
    (ArithmeticTypingShiftSetup.source_auxiliary G (source_transport H) MS) NA).
 - exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Natural [a;av] (source_syntax_cover G H HM)
    (original_model G (old_source H) MP) (ArithmeticTypingShiftSetup.source_original G (source_transport H) MS) HN).
Defined.
Definition target_insert G H r k C n D E A Anew a av (HM:derives G (conditions H))
 (HE:derives G (complete (old_source H) (old_target H) r k C n D E))
 (HW:derives G (replaced (old_target H) r n E A Anew))
 (HT:derives G (typing (old_target H) n D Anew (unary TSort a)))
 (HN:derives G (fact (syntax_table (old_source H)) (Succ (syntax_bound (old_source H))) Natural [a;av])) : derives G
 (ArithmeticTypedInsertion.extension (target_transport H) n D Anew).
Proof.
 pose proof (old_target_model G H HM) as MP;pose proof (target_transport_model G H HM) as MS.
 assert (NE:derives G (ArithmeticHereditaryNormalSyntax.environment (old_target H) n E)) by
  (eapply and_left;eapply and_right;eapply and_right;exact HE).
 pose proof (ArithmeticHereditaryNormal.replace_normal G (old_target H) r n E A Anew MP HW NE) as NA.
 eapply ArithmeticTypedInsertion.construct;[exact MS| | |].
 - exact (ArithmeticTypedClassShift.source_typing G (old_target H) (target_transport H) n D Anew (unary TSort a)
    MP MS (target_syntax_cover G H HM) (target_normal_cover G H HM) HT).
 - exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal [n;Anew]
    (target_normal_cover G H HM) (target_syntax_cover G H HM) (original_model G (old_target H) MP)
    (ArithmeticTypingShiftSetup.source_original G (target_transport H) MS) (normal_model G (old_target H) MP)
    (ArithmeticTypingShiftSetup.source_auxiliary G (target_transport H) MS) NA).
 - exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Natural [a;av] (numeric_cover G H HM)
    (original_model G (old_source H) (source_model G H HM)) (ArithmeticTypingShiftSetup.source_original G (target_transport H) MS) HN).
Defined.
Definition frame_intro G H r k C n D E A Anew Y U (HM:derives G (conditions H))
 (HE:derives G (complete (old_source H) (old_target H) r k C n D E))
 (HT:derives G (typing (old_source H) k C A U))
 (HW:derives G (replaced (old_target H) r n E A Anew))
 (HI:derives G (ArithmeticTypedInsertion.extension (source_transport H) k C A))
 (HD:derives G (ArithmeticTypedInsertion.extension (target_transport H) n D Anew))
 (HY:derives G (ArithmeticIteratedEnvironmentSyntax.envshift (ArithmeticWorkerConstructionSetup.lifts (worker H)) E Y))
 (HR:derives G (ArithmeticWorkerConstructionSyntax.rooted (worker H) n (ArithmeticLiftedEnvironmentSyntax.lifted Y))) : derives G
 (frame H r k C n D E A Anew Y U).
Proof. do 8 (apply and_intro;[assumption|]);apply eq_reflexivity. Defined.
Definition point H r k C n D E A Anew Y:=And
 (ArithmeticIteratedEnvironmentSyntax.envshift (ArithmeticWorkerConstructionSetup.lifts (worker H)) E Y)
 (And (ArithmeticWorkerConstructionSyntax.rooted (worker H) n (ArithmeticLiftedEnvironmentSyntax.lifted Y))
 (complete (new_source H) (new_target H) r (Succ k) (binary GExtend C A)
  (Succ n) (binary GExtend D Anew) (ArithmeticLiftedEnvironmentSyntax.lifted Y))).
Definition result H r k C n D E A Anew:=BEx
 (ArithmeticIteratedEnvironmentSetup.target_bound (ArithmeticWorkerConstructionSetup.lifts (worker H)))
 (point (rename_parameters Datatypes.S H) (shift_term r) (shift_term k) (shift_term C) (shift_term n)
 (shift_term D) (shift_term E) (shift_term A) (shift_term Anew) (Var 0)).
Lemma point_bounded H r k C n D E A Anew Y : bounded (point H r k C n D E A Anew Y).
Proof. apply bounded_and;[apply fact_bounded|apply bounded_and;[apply ArithmeticWorkerConstructionSyntax.rooted_bounded|apply complete_bounded]]. Qed.
Lemma result_bounded H r k C n D E A Anew : bounded (result H r k C n D E A Anew).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename H r k C n D E A Anew Y f : rename_formula f (point H r k C n D E A Anew Y)=
 point (rename_parameters f H) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n)
 (rename_term f D) (rename_term f E) (rename_term f A) (rename_term f Anew) (rename_term f Y).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticIteratedEnvironmentSyntax.envshift_rename,
 ArithmeticWorkerConstructionSyntax.rooted_rename,complete_rename;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename,
 !ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Lemma point_subst H r k C n D E A Anew Y f : subst_formula f (point H r k C n D E A Anew Y)=
 point (subst_parameters f H) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n)
 (subst_term f D) (subst_term f E) (subst_term f A) (subst_term f Anew) (subst_term f Y).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticIteratedEnvironmentSyntax.envshift_subst,
 ArithmeticWorkerConstructionSyntax.rooted_subst,complete_subst;cbn [subst_term];rewrite !ArithmeticContextInsertionSyntax.binary_subst,
 !ArithmeticLiftedEnvironmentSyntax.lifted_subst;reflexivity. Qed.
Lemma result_rename H r k C n D E A Anew f : rename_formula f (result H r k C n D E A Anew)=
 result (rename_parameters f H) (rename_term f r) (rename_term f k) (rename_term f C) (rename_term f n)
 (rename_term f D) (rename_term f E) (rename_term f A) (rename_term f Anew).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite point_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma result_subst H r k C n D E A Anew f : subst_formula f (result H r k C n D E A Anew)=
 result (subst_parameters f H) (subst_term f r) (subst_term f k) (subst_term f C) (subst_term f n)
 (subst_term f D) (subst_term f E) (subst_term f A) (subst_term f Anew).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite point_subst,parameters_lift,!lift_shift;reflexivity. Qed.
Definition introduce G H r k C n D E A Anew Y (HP:derives G (point H r k C n D E A Anew Y)) : derives G
 (result H r k C n D E A Anew).
Proof.
 apply (ex_intro _ _ Y);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst,!instantiate_shift_term;
 cbn [subst_term replace_zero];apply and_intro;[|exact HP].
 apply reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [E;Y] 1 (and_left _ _ _ HP)).
Defined.
Definition construct G H r k C n D E A Anew a av (HM:derives G (conditions H))
 (HE:derives G (complete (old_source H) (old_target H) r k C n D E))
 (HT:derives G (typing (old_source H) k C A (unary TSort a)))
 (NA:derives G (ArithmeticHereditaryNormalSyntax.normal (old_source H) k A))
 (HN:derives G (fact (syntax_table (old_source H)) (Succ (syntax_bound (old_source H))) Natural [a;av]))
 (HW:derives G (replaced (old_target H) r n E A Anew))
 (HD:derives G (typing (old_target H) n D Anew (unary TSort a))) : derives G
 (result H r k C n D E A Anew).
Proof.
 pose proof (source_insert G H k C A a av HM HT NA HN) as HSource.
 pose proof (target_insert G H r k C n D E A Anew a av HM HE HW HD HN) as HTarget.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite complete_rename in PHE.
 pose proof (renaming _ _ Datatypes.S HT) as PHT;rewrite typing_rename in PHT.
 pose proof (renaming _ _ Datatypes.S HW) as PHW;rewrite replaced_rename in PHW.
 pose proof (renaming _ _ Datatypes.S HSource) as PHSource;rewrite ArithmeticTypedInsertion.extension_rename in PHSource.
 pose proof (renaming _ _ Datatypes.S HTarget) as PHTarget;rewrite ArithmeticTypedInsertion.extension_rename in PHTarget.
 assert (HEscope:derives G (scoped (old_target H) n k E)) by (eapply and_left;eapply and_right;exact HE).
 eapply ex_elim;[exact (ArithmeticTypedEnvironmentLift.construct G (worker H) n k E (worker_model G H HM) HEscope)|].
 unfold shift_formula;rewrite result_rename.
 eapply introduce;apply and_intro;[eapply and_left;eapply and_right;apply here|].
 apply and_intro;[eapply and_left;eapply and_right;eapply and_right;apply here|].
 eapply ArithmeticTypedLiftEnvironment.complete;
 [eapply frame_intro;[relax PHM|relax PHE|relax PHT|relax PHW|relax PHSource|relax PHTarget|
  eapply and_left;eapply and_right;apply here|eapply and_left;eapply and_right;eapply and_right;apply here]|
  eapply and_right;eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticTypedLiftConstruction.
Print Assumptions ArithmeticTypedLiftConstruction.construct.
