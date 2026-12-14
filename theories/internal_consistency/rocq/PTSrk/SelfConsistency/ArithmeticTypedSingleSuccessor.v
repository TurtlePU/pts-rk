(** Successor entries use an actual original numeral and old-context lookup.
    Neither variable typing nor existence of the environment entry is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticModelCarrier ArithmeticRelativeModelCarrier
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticIdentityReplaceSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypingContext ArithmeticTypingShiftSetup
 ArithmeticTypingShiftCarrier ArithmeticTypedClassShift ArithmeticTypedLiftSetup ArithmeticTypedLiftOperations
 ArithmeticTypedLiftFresh ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticTypedSingleOperations
 ArithmeticTypedSingleInput ArithmeticTypedSingleVariable ArithmeticTypedSingleLookups ArithmeticTypedSingleReplacement
 ArithmeticNaturalTotality ArithmeticVariableListBounds ArithmeticNumericEnvelopes ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticTypedSingleSuccessor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame.ArithmeticTypedSingleFrame.
Definition variable_typing G H n D t U E i b V
 (HM:derives G (conditions H))
 (HT:derives G (ArithmeticTypedEnvironmentSyntax.typing (source H) n D t U))
 (HL:derives G (fact (lookup_table H) (Succ (lookup_bound H)) Lookup [D;i;V]))
 (HN:derives G (fact (ArithmeticIdentityReplaceSetup.syntax_table (identity H)) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))) Natural [b;i]))
 (HI:derives G (Le (Succ i) n))
 (HG:derives G (ArithmeticTypedEnvironmentSyntax.get (worker_source H) E i (unary TVar b))) :
 derives G (ArithmeticTypedEnvironmentSyntax.typing (target H) n D (unary TVar b) V).
Proof.
 pose proof (models G H HM) as M.
 pose proof (ArithmeticTypedLiftSetup.target_transport_model G (lift_setup H) M) as MT.
 eapply ArithmeticRelativeModelCarrier.two_model_fact;
 [exact (ArithmeticTypedLiftSetup.target_output_normal_cover G (lift_setup H) M)|exact (ArithmeticTypedLiftSetup.target_output_cover G (lift_setup H) M)|
 exact (ArithmeticTypingShiftSetup.target_original G (target_transport H) MT)|
 exact (ArithmeticHereditaryNormalSetup.original_model G (target H) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M))|
 exact (ArithmeticTypingShiftSetup.target_auxiliary G (target_transport H) MT)|
 exact (ArithmeticHereditaryNormalSetup.normal_model G (target H) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M))|].
 eapply ArithmeticTypedSingleVariable.construct;[exact MT| | | |exact HI|].
 - eapply ArithmeticTypingContext.typing_context;
   [exact (ArithmeticTypingShiftSetup.source_auxiliary G (target_transport H) MT)|].
   exact (ArithmeticTypedClassShift.source_typing G (source H) (target_transport H) n D t U
    (ArithmeticTypedLiftSetup.source_model G (lift_setup H) M) MT (ArithmeticTypedLiftSetup.numeric_cover G (lift_setup H) M)
    (ArithmeticTypedSingleOperations.source_target_normal G H HM) HT).
 - exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Natural [b;i]
    (ArithmeticTypedSingleOperations.identity_target_cover G H HM)
    (ArithmeticIdentityReplaceSetup.original_model G (identity H) (identity_model G H HM)) (ArithmeticTypingShiftSetup.source_original G (target_transport H) MT) HN).
 - eapply ArithmeticModelCarrier.original_fact;
   [eapply transitive;[exact (lookup_identity_cover G H HM)|exact (ArithmeticTypedSingleOperations.identity_target_cover G H HM)]|
    exact (lookup_model G H HM)|exact (ArithmeticTypingShiftSetup.source_original G (target_transport H) MT)|exact HL].
 - eapply transitive;[apply reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet)
    [E;i;unary TVar b] 2 HG)|].
   eapply transitive;[exact (variable_cover G H HM)|exact (ArithmeticTypedSingleVariable.source_context_cover G (target_transport H) MT)].
Defined.
Definition at_numeral G H r n D A u a av E i V B b
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E))
 (HI:derives G (Le (Succ i) n))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup (new_source H) D i V))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (new_source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H))) Shift [Zero;V;B]))
 (HN:derives G (fact (ArithmeticIdentityReplaceSetup.syntax_table (identity H)) (Succ (ArithmeticIdentityReplaceSetup.syntax_bound (identity H))) Natural [b;i])) :
 derives G (ArithmeticTypedEnvironmentSyntax.witness (new_source H) (target H) r (Succ n) (binary GExtend D A) n D (binary GExtend E u) (Succ i) B).
Proof.
 pose proof (models G H HM) as M.
 pose proof (type_typing G H r n D A u a av E HF) as HT.
 pose proof (ArithmeticTypedSingleOperations.recover G H n D A (unary TSort a) i V HM HT HI HL) as HV.
 pose proof (ArithmeticTypedSingleOperations.lookup_normal G H n D A (unary TSort a) i V HM HT HV) as NV.
 pose proof (root G H r n D A u a av E HM HF) as HR.
 pose proof (ArithmeticTypedSingleLookups.source_identity G (worker H) (identity H) n E i b
  (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (identity_model G H HM) (identity_syntax_cover G H HM) (identity_worker_cover G H HM)
  (normal_bound G H r n D A u a av E HM HF) (identity_value G H r n D A u a av E HF) HN HI) as HG.
 pose proof (ArithmeticTypedSingleInput.construct G (worker H) (identity H) (new_source H) n V B
  (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (identity_model G H HM) (ArithmeticTypedLiftSetup.new_source_model G (lift_setup H) M)
  (identity_syntax_cover G H HM) (identity_normal_cover G H HM) (ArithmeticTypedLiftSetup.source_completion_cover G (lift_setup H) M) NV HS) as HB.
 eapply ArithmeticTypedEnvironment.witness_intro.
 - exact (ArithmeticTypedSingleLookups.successor G (worker H) (target H) n E u i (unary TVar b)
    (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M)
    (ArithmeticTypedLiftOperations.target_completion_cover G (lift_setup H) M) (ArithmeticTypedLiftSetup.target_worker_cover G (lift_setup H) M) HR HG).
 - apply ArithmeticTypedLiftFresh.variable_entry.
   exact (ArithmeticTypedSingleReplacement.construct G (worker H) (identity H) (target H) r n D E V u (unary TVar b) B
    (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (identity_model G H HM) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M)
    (identity_syntax_cover G H HM) (identity_worker_cover G H HM)
    (ArithmeticTypedLiftOperations.target_completion_cover G (lift_setup H) M) (ArithmeticTypedLiftSetup.target_worker_cover G (lift_setup H) M)
    (worker_rank_bound G H r n D A u a av E HF) NV (identity_value G H r n D A u a av E HF) HR
    (and_right _ _ _ HB) (and_left _ _ _ HB)
    (variable_typing G H n D A (unary TSort a) E i b V HM HT HV HN HI HG)).
Defined.
Definition construct G H r n D A u a av E i V B
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E))
 (HI:derives G (Le (Succ i) n))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup (new_source H) D i V))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (new_source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H))) Shift [Zero;V;B])) :
 derives G (ArithmeticTypedEnvironmentSyntax.witness (new_source H) (target H) r (Succ n) (binary GExtend D A) n D (binary GExtend E u) (Succ i) B).
Proof.
 assert (HC:derives G (Le (ArithmeticNumericEnvelopes.head_limit i) (ArithmeticIdentityReplaceSetup.syntax_bound (identity H)))).
 { eapply transitive;[apply ArithmeticVariableListBounds.numeric_capacity;
   eapply transitive;[apply forget_successor;exact HI|exact (normal_bound G H r n D A u a av E HM HF)]|
   exact (ArithmeticIdentityReplaceSetup.identity_capacity G (identity H) (identity_model G H HM))]. }
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite frame_rename in PF.
 pose proof (renaming _ _ Datatypes.S HI) as PI;cbn [rename_formula rename_term] in PI.
 pose proof (renaming _ _ Datatypes.S HL) as PL;rewrite ArithmeticTypedEnvironmentSyntax.lookup_rename in PL.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 eapply ex_elim;[exact (ArithmeticNaturalTotality.natural_total G _ _ i
  (ArithmeticIdentityReplaceSetup.original_model G (identity H) (identity_model G H HM)) HC)|].
 unfold shift_formula;rewrite ArithmeticTypedEnvironmentSyntax.witness_rename;cbn [rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename.
 eapply (at_numeral _ (rename_parameters Datatypes.S H));
 [apply under;exact PM|apply under;exact PF|apply under;exact PI|
  apply under;exact PL|apply under;exact PS|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticTypedSingleSuccessor.
Print Assumptions ArithmeticTypedSingleSuccessor.variable_typing.
Print Assumptions ArithmeticTypedSingleSuccessor.construct.

