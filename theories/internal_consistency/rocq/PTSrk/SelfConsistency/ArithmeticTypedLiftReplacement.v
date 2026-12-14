(** Constructed lifted replacements become actual typed-environment entries.
    Both the worker result and typing are exported through proved model inclusion. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedReplacementLift ArithmeticTypedClassShift.
Module ArithmeticTypedLiftReplacement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.
Definition syntax_cover G P Q J
 (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (CH:derives G (ArithmeticTypedReplacementLift.cover P Q))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound Q) (syntax_bound J))) : derives G
 (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) (syntax_bound J)).
Proof. eapply transitive;[exact CH|eapply transitive;[exact (ArithmeticTypingShiftCarrier.shift_target_bound G Q MQ)|exact CO]]. Defined.
Definition export G P Q J r n F s D u w
 (MP:derives G (conditions P))
 (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (MJ:derives G (ArithmeticHereditaryNormalSetup.conditions J))
 (CH:derives G (ArithmeticTypedReplacementLift.cover P Q))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound Q) (syntax_bound J)))
 (CA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound Q) (normal_bound J)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound J)))
 (HW:derives G (fact (destination_table P) (Succ (destination_bound P))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;F;s;w]))
 (HT:derives G (ArithmeticTypedReplacementLift.output_typing Q n D u w)) : derives G
 (replacement J r n D F s u).
Proof.
 eapply ArithmeticTypedEnvironment.replacement_intro.
 - exact (ArithmeticHereditaryCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticHereditaryProgram.Replace [r;n;F;s;w]
    CW (syntax_cover G P Q J MQ CH CO)
    (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P MP))
    (original_model G J MJ) (destination_model G P MP) (ArithmeticHereditaryNormalSetup.worker_model G J MJ) HW).
 - exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Typing [n;D;u;w]
    CA CO (ArithmeticTypingShiftSetup.target_original G Q MQ) (original_model G J MJ)
    (ArithmeticTypingShiftSetup.target_auxiliary G Q MQ) (normal_model G J MJ) HT).
Defined.
Definition result_export G P Q J r n F s D u v
 (MP:derives G (conditions P))
 (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (MJ:derives G (ArithmeticHereditaryNormalSetup.conditions J))
 (CH:derives G (ArithmeticTypedReplacementLift.cover P Q))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound Q) (syntax_bound J)))
 (CA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound Q) (normal_bound J)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound J)))
 (HR:derives G (ArithmeticTypedReplacementLift.result P Q r n F s D u v)) : derives G
 (replacement J r n D F s u).
Proof.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticTypingShiftSetup.conditions_rename in PMQ;cbn [map rename_term] in PMQ.
 pose proof (renaming _ _ Datatypes.S MJ) as PMJ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (renaming _ _ Datatypes.S CH) as PCH;rewrite ArithmeticTypedReplacementLift.cover_rename in PCH;cbn [map rename_term] in PCH.
 pose proof (renaming _ _ Datatypes.S CO) as PCO;cbn [rename_formula] in PCO;cbn [map rename_term] in PCO.
 pose proof (renaming _ _ Datatypes.S CA) as PCA;cbn [rename_formula] in PCA;cbn [map rename_term] in PCA.
 pose proof (renaming _ _ Datatypes.S CW) as PCW;cbn [rename_formula] in PCW;cbn [map rename_term] in PCW.
 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite replacement_rename.
 eapply (export _ (rename_parameters Datatypes.S P) (ArithmeticTypingShiftSetup.rename_parameters Datatypes.S Q)
  (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S J));
 [relax PMP|relax PMQ|relax PMJ|relax PCH|relax PCO|relax PCA|relax PCW|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;eapply and_right;apply here].
Defined.
Definition lift G P Q J r n D E A u Y s F z
 (MP:derives G (conditions P))
 (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (MJ:derives G (ArithmeticHereditaryNormalSetup.conditions J))
 (CH:derives G (ArithmeticTypedReplacementLift.cover P Q))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound Q) (syntax_bound J)))
 (CA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound Q) (normal_bound J)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound J)))
 (CS:derives G (Le (syntax_bound (source P)) (ArithmeticTypingShiftSetup.src_bound Q)))
 (CN:derives G (Le (normal_bound (source P)) (ArithmeticTypingShiftSetup.src_bound Q)))
 (NE:derives G (source_environment P n E))
 (HF:derives G (ArithmeticIteratedEnvironmentSyntax.envshift (lifts P) E Y))
 (HR:derives G (rooted P n (lifted Y)))
 (BS:derives G (Le s (range_bound P)))
 (HI:derives G (shifted P Zero A s))
 (HD:derives G (ArithmeticTypedReplacementLift.insertion Q n D F))
 (HU:derives G (shifted P Zero u z))
 (HE:derives G (replacement (source P) r n D E A u)) : derives G
 (replacement J r (Succ n) F (lifted Y) s z).
Proof.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticTypingShiftSetup.conditions_rename in PMQ;cbn [map rename_term] in PMQ.
 pose proof (renaming _ _ Datatypes.S MJ) as PMJ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (renaming _ _ Datatypes.S CH) as PCH;rewrite ArithmeticTypedReplacementLift.cover_rename in PCH;cbn [map rename_term] in PCH.
 pose proof (renaming _ _ Datatypes.S CO) as PCO;cbn [rename_formula] in PCO;cbn [map rename_term] in PCO.
 pose proof (renaming _ _ Datatypes.S CA) as PCA;cbn [rename_formula] in PCA;cbn [map rename_term] in PCA.
 pose proof (renaming _ _ Datatypes.S CW) as PCW;cbn [rename_formula] in PCW;cbn [map rename_term] in PCW.
 pose proof (renaming _ _ Datatypes.S CS) as PCS;cbn [rename_formula] in PCS;cbn [map rename_term] in PCS.
 pose proof (renaming _ _ Datatypes.S CN) as PCN;cbn [rename_formula] in PCN;cbn [map rename_term] in PCN.
 pose proof (renaming _ _ Datatypes.S NE) as PNE;rewrite source_environment_rename in PNE;cbn [map rename_term] in PNE.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticIteratedEnvironmentSyntax.envshift_rename in PHF;cbn [map rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite rooted_rename in PHR;cbn [map rename_term] in PHR.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;cbn [map rename_term] in PBS.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite shifted_rename in PHI;cbn [map rename_term] in PHI.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;rewrite ArithmeticTypedReplacementLift.insertion_rename in PHD;cbn [map rename_term] in PHD.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;rewrite shifted_rename in PHU;cbn [map rename_term] in PHU.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite replacement_rename,lifted_rename;cbn [rename_term].
 eapply (result_export _ (rename_parameters Datatypes.S P) (ArithmeticTypingShiftSetup.rename_parameters Datatypes.S Q)
  (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S J));
 [relax PMP|relax PMQ|relax PMJ|relax PCH|relax PCO|relax PCA|relax PCW|].
 eapply ArithmeticTypedReplacementLift.lift_entry;
 [relax PMP|relax PMQ|relax PCH|eapply and_left;eapply and_right;apply here|
  relax PNE|relax PHF|relax PHR|relax PBS|relax PHI| |relax PHD|relax PHU].
 eapply ArithmeticTypedClassShift.source_typing;
 [eapply source_conditions;relax PMP|relax PMQ|relax PCS|relax PCN|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticTypedLiftReplacement.
Print Assumptions ArithmeticTypedLiftReplacement.lift.
