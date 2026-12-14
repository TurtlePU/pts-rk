(** Construct the fresh typed entry of a full binder lift from the old
    declaration replacement and actual target context extension. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypingShiftOperations ArithmeticTypingShift ArithmeticContextInsertionSyntax ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticTypedReplacementLift ArithmeticTypedClassShift ArithmeticTypedLiftReplacement ArithmeticTypedFreshVariable ArithmeticTypedInsertion ArithmeticTypedLiftLookups ArithmeticHereditaryConstructors ArithmeticEnvironmentLookupShiftConstruction ArithmeticWorkerConstructionOperations ArithmeticWorkerConstructionLift ArithmeticCallBounds ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticTreeCodes ArithmeticWorkerTransportSyntax ArithmeticSuccessorDeductions ArithmeticArgumentPruning.
Module ArithmeticTypedLiftFresh.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.
Import ArithmeticCallBounds.ArithmeticCallBounds ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticArgumentPruning.ArithmeticArgumentPruning.
Definition variable_not_lambda G a : derives G (Not (lambda (unary TVar a))).
Proof.
 apply imp_intro;eapply eliminate;[|apply here].
 unfold raise;cbn [rename_formula].
 eapply imp_elim;[apply (numeral_distinct (tag_number TVar) (tag_number TLam));discriminate|].
 eapply ArithmeticPairDeductions.first;apply here.
Defined.
Definition variable_entry G P K r k C n D E A a
 (HE:derives G (replacement K r n D E A (unary TVar a))) : derives G
 (entry P K r k C n D E A (unary TVar a)).
Proof. apply and_intro;[exact HE|apply imp_intro,false_elim;eapply imp_elim;[apply variable_not_lambda|apply here]]. Defined.
Definition range_completion G P (MP:derives G (conditions P)) : derives G
 (Le (range_bound P) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))).
Proof. eapply transitive;[exact (call_field G Scope [range_bound P;range_bound P] 0)|exact (sort_scope_cover G P MP)]. Defined.
Definition fresh_bound G P n Y (MP:derives G (conditions P)) (HR:derives G (rooted P n (lifted Y))) : derives G
 (Le (unary TVar (nc 0)) (range_bound P)).
Proof. eapply transitive;[apply forget_successor,second_bound|exact (ArithmeticWorkerConstructionOperations.state_bound G P n (lifted Y) MP HR)]. Defined.
Definition context_bound G P Q n Y (MP:derives G (conditions P))
 (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (CH:derives G (ArithmeticTypedReplacementLift.cover P Q)) (HR:derives G (rooted P n (lifted Y))) : derives G
 (Le (unary TVar (nc 0)) (ArithmeticTypingShiftSetup.context_bound Q)).
Proof. eapply transitive;[exact (fresh_bound G P n Y MP HR)|].
 eapply transitive;[exact (range_completion G P MP)|].
 eapply transitive;[exact CH|exact (ArithmeticTypingShiftSetup.shift_context_capacity G Q MQ)]. Defined.
Definition get G P Q J n Y
 (MP:derives G (conditions P))
 (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (MJ:derives G (ArithmeticHereditaryNormalSetup.conditions J))
 (CH:derives G (ArithmeticTypedReplacementLift.cover P Q))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound Q) (syntax_bound J)))
 (CA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound Q) (normal_bound J)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound J)))
 (HR:derives G (rooted P n (lifted Y))) : derives G
 (ArithmeticTypedEnvironmentSyntax.get J (lifted Y) Zero (unary TVar (nc 0))).
Proof.
 eapply ArithmeticTypedLiftLookups.export_lookup;
 [exact MP|exact MJ|exact (ArithmeticTypedLiftReplacement.syntax_cover G P Q J MQ CH CO)|exact CW|].
 eapply ArithmeticHereditaryConstructors.get_zero;
 [exact (ArithmeticHereditaryNaturalitySetup.lookup_model G (transport P) (transport_conditions G P MP))|].
 eapply ArithmeticEnvironmentLookupShiftConstruction.head_bound;
 [exact (ArithmeticWorkerConstructionOperations.state_bound G P n (lifted Y) MP HR)|apply zero|
 exact (fresh_bound G P n Y MP HR)|exact (ArithmeticHereditaryNaturalitySetup.lookup_capacity G (transport P) (transport_conditions G P MP))].
Defined.
Definition from_result G P Q J r n D Anew Y B
 (MP:derives G (conditions P))
 (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (MJ:derives G (ArithmeticHereditaryNormalSetup.conditions J))
 (CH:derives G (ArithmeticTypedReplacementLift.cover P Q))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound Q) (syntax_bound J)))
 (CA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound Q) (normal_bound J)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound J)))
 (HR:derives G (rooted P n (lifted Y)))
 (HD:derives G (ArithmeticTypedInsertion.extension Q n D Anew))
 (HE:derives G (replace_witness P r (Succ n) Zero (lifted Y) B Anew)) : derives G
 (replacement J r (Succ n) (binary GExtend D Anew) (lifted Y) B (unary TVar (nc 0))).
Proof.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite conditions_rename in PMP;cbn [map rename_term] in PMP.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticTypingShiftSetup.conditions_rename in PMQ;cbn [map rename_term] in PMQ.
 pose proof (renaming _ _ Datatypes.S MJ) as PMJ;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PMJ;cbn [map rename_term] in PMJ.
 pose proof (renaming _ _ Datatypes.S CH) as PCH;rewrite ArithmeticTypedReplacementLift.cover_rename in PCH;cbn [map rename_term] in PCH.
 pose proof (renaming _ _ Datatypes.S CO) as PCO;cbn [rename_formula] in PCO;cbn [map rename_term] in PCO.
 pose proof (renaming _ _ Datatypes.S CA) as PCA;cbn [rename_formula] in PCA;cbn [map rename_term] in PCA.
 pose proof (renaming _ _ Datatypes.S CW) as PCW;cbn [rename_formula] in PCW;cbn [map rename_term] in PCW.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite rooted_rename in PHR;cbn [map rename_term] in PHR.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;rewrite ArithmeticTypedInsertion.extension_rename in PHD;cbn [map rename_term] in PHD.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite replacement_rename,lifted_rename,binary_rename,unary_rename;cbn [rename_term nc].
 eapply (ArithmeticTypedLiftReplacement.export _ (rename_parameters Datatypes.S P)
  (ArithmeticTypingShiftSetup.rename_parameters Datatypes.S Q) (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S J));
 [relax PMP|relax PMQ|relax PMJ|relax PCH|relax PCO|relax PCA|relax PCW|eapply and_left;eapply and_right;apply here|].
 eapply ArithmeticTypedFreshVariable.construct;
 [relax PMQ|relax PHD| |eapply context_bound;[relax PMP|relax PMQ|relax PCH|relax PHR]].
 eapply ArithmeticTypedReplacementLift.export_shift;
 [relax PMP|relax PMQ|relax PCH|eapply and_right;eapply and_right;apply here].
Defined.
Definition construct G P Q J K r k C n D E A Anew Y B
 (MP:derives G (conditions P))
 (MQ:derives G (ArithmeticTypingShiftSetup.conditions Q))
 (MJ:derives G (ArithmeticHereditaryNormalSetup.conditions J))
 (CH:derives G (ArithmeticTypedReplacementLift.cover P Q))
 (CO:derives G (Le (ArithmeticTypingShiftSetup.out_bound Q) (syntax_bound J)))
 (CA:derives G (Le (ArithmeticTypingShiftSetup.out_aux_bound Q) (normal_bound J)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound J)))
 (HR:derives G (rooted P n (lifted Y)))
 (HD:derives G (ArithmeticTypedInsertion.extension Q n D Anew))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;E;A;Anew]))
 (NE:derives G (source_environment P n E))
 (HY:derives G (ArithmeticIteratedEnvironmentSyntax.envshift (lifts P) E Y))
 (BS:derives G (Le B (range_bound P))) (HA:derives G (shifted P Zero A B)) : derives G
 (witness K J r (Succ k) C (Succ n) (binary GExtend D Anew) (lifted Y) Zero B).
Proof.
 eapply ArithmeticTypedEnvironment.witness_intro.
 - exact (get G P Q J n Y MP MQ MJ CH CO CA CW HR).
 - apply variable_entry;eapply from_result;
   [exact MP|exact MQ|exact MJ|exact CH|exact CO|exact CA|exact CW|exact HR|exact HD|].
   exact (ArithmeticWorkerConstructionLift.with_shift G P r n E A Anew Y B MP HF NE HY HR BS HA).
Defined.
End ArithmeticTypedLiftFresh.
Print Assumptions ArithmeticTypedLiftFresh.variable_not_lambda.
Print Assumptions ArithmeticTypedLiftFresh.construct.
