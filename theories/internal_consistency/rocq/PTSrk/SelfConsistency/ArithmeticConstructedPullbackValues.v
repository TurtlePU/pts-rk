(** Construct the exact original structural count from scope, export that same count into the retained output counting model, and package the complete quantitative pullback with its genuine certificates. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedNormalStepInput ArithmeticConstructedPullbackSyntax ArithmeticPullback ArithmeticPullbackBounds ArithmeticPullbackSetup ArithmeticPullbackExport ArithmeticPullbackInput ArithmeticStandardExtensionSetup ArithmeticStandardExtensionModels ArithmeticCountedModelSyntax ArithmeticCountedModelBounds ArithmeticModelCarrier ArithmeticTermNodesProgram ArithmeticTermNodesSyntax ArithmeticTermNodesTotality ArithmeticFiniteSetActions.
Module ArithmeticConstructedPullbackValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticConstructedNormalStepInput.ArithmeticConstructedNormalStepInput.
Definition raw_scope G B R N H S Q n start j s u f (HI:derives G (inputs B R N H S Q n start j s u)) (HF:derives G (ArithmeticCountedModelSyntax.point B f)) : derives G (fact (f 0) (Succ (raw B)) Scope [n;s]).
Proof. exact (ArithmeticModelCarrier.original_fact G B (raw B) R (f 0) Scope [n;s] (raw_source G B) (original_model G B R N H S Q n start j s u HI) (ArithmeticCountedModelSyntax.model_at G B f 0 ltac:(lia) HF) (scope G B R N H S Q n start j s u HI)). Defined.
Definition node_count G B R N H S Q n start j s u f (HI:derives G (inputs B R N H S Q n start j s u)) (HF:derives G (ArithmeticCountedModelSyntax.point B f)) : derives G (ArithmeticTermNodesSyntax.result (nodes B) (f 22) s).
Proof. exact (ArithmeticTermNodesTotality.total G (raw B) (f 0) (nodes B) (f 22) n s (ArithmeticCountedModelSyntax.model_at G B f 0 ltac:(lia) HF) (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) HF) (reflexive G _) (raw_scope G B R N H S Q n start j s u f HI HF)). Defined.
Definition finish G B R N H S f g K D Q U V L E h k X Y Z n t j u v z
 (HM:derives G (ArithmeticPullbackSetup.models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (inputs B R N H S X n t j u v))
 (BU:derives G (Le U (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 (BV:derives G (Le V (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 (BY:derives G (Le Y (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 (HZ:derives G (ArithmeticTermNodesProgram.fact (nodes B) (f 22) u z)) : derives G (ArithmeticConstructedPullbackSyntax.package B n t j u v).
Proof.
 pose proof (ArithmeticPullbackSetup.small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (ArithmeticPullbackSetup.large G B R N H S f g K D Q U V L E h k X Y Z HM) as MC.
 pose proof (ArithmeticStandardExtensionSetup.extension G (ArithmeticPullbackBounds.limit B) U V L E h k MC) as MG.
 pose proof (ArithmeticStandardExtensionSetup.counted G (ArithmeticPullbackBounds.limit B) U V L E h k MC) as MF.
 pose proof (ArithmeticPullbackExport.nodes G B R N H S f g (ArithmeticPullbackBounds.limit B) U V L E h k u z MB MC (ArithmeticPullbackBounds.seed_limit G B) HZ) as HZC.
 eapply (ArithmeticConstructedPullbackSyntax.introduce G B n t j u v U V Y (k 3) (k 4) (k 5) (k 6) (h 22) z).
 - exact BU.
 - exact BV.
 - exact BY.
 - exact (ArithmeticStandardExtensionModels.bound_at G (ArithmeticPullbackBounds.limit B) h k 3 ltac:(lia) MG).
 - exact (ArithmeticStandardExtensionModels.bound_at G (ArithmeticPullbackBounds.limit B) h k 4 ltac:(lia) MG).
 - exact (ArithmeticStandardExtensionModels.bound_at G (ArithmeticPullbackBounds.limit B) h k 5 ltac:(lia) MG).
 - exact (ArithmeticStandardExtensionModels.bound_at G (ArithmeticPullbackBounds.limit B) h k 6 ltac:(lia) MG).
 - exact (ArithmeticCountedModelSyntax.bound_at G (ArithmeticPullbackBounds.limit B) h 22 ltac:(lia) MF).
 - apply reflects;exact (field_bound G (h 22) (Succ (nodes (ArithmeticPullbackBounds.limit B))) Context [u;z] 1 HZC).
 - unfold ArithmeticConstructedPullbackSyntax.point.
   apply and_intro;[exact (ArithmeticStandardExtensionSetup.original G (ArithmeticPullbackBounds.limit B) U V L E h k MC)|].
   apply and_intro;[exact (ArithmeticStandardExtensionSetup.normal G (ArithmeticPullbackBounds.limit B) U V L E h k MC)|].
   apply and_intro;[exact (ArithmeticPullbackSetup.output_step G B R N H S f g K D Q U V L E h k X Y Z HM)|].
   apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G (ArithmeticPullbackBounds.limit B) h k 3 ltac:(lia) MG)|].
   apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G (ArithmeticPullbackBounds.limit B) h k 4 ltac:(lia) MG)|].
   apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G (ArithmeticPullbackBounds.limit B) h k 5 ltac:(lia) MG)|].
   apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G (ArithmeticPullbackBounds.limit B) h k 6 ltac:(lia) MG)|].
   apply and_intro;[exact (ArithmeticCountedModelSyntax.model_at G (ArithmeticPullbackBounds.limit B) h 22 ltac:(lia) MF)|].
   apply and_intro;[exact HZC|].
   eapply (ArithmeticPullback.transport G B R N H S f g K D Q U V L E h k X Y Z n t j u v z HM).
   unfold ArithmeticPullbackInput.inputs;apply and_intro;[exact (scope G B R N H S X n t j u v HI)|].
   apply and_intro;[exact (source G B R N H S X n t j u v HI)|apply and_intro;[exact (step G B R N H S X n t j u v HI)|exact HZ]].
Defined.
Definition with_models G B R N H S f g K D Q U V L E h k X Y Z n t j u v
 (HM:derives G (ArithmeticPullbackSetup.models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (inputs B R N H S X n t j u v))
 (BU:derives G (Le U (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 (BV:derives G (Le V (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 (BY:derives G (Le Y (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 : derives G (ArithmeticConstructedPullbackSyntax.package B n t j u v).
Proof.
 pose proof (node_count G B R N H S X n t j u v f HI (ArithmeticStandardExtensionSetup.counted G B R N H S f g (ArithmeticPullbackSetup.small G B R N H S f g K D Q U V L E h k X Y Z HM))) as HC.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticPullbackSetup.models_rename in PM.
 pose proof (renaming _ _ Datatypes.S BU) as PU;cbn [rename_formula] in PU;unfold ArithmeticFiniteSetActions.capacity in PU;cbn [rename_term] in PU;rewrite ArithmeticPullbackBounds.limit_rename in PU.
 pose proof (renaming _ _ Datatypes.S BV) as PV;cbn [rename_formula] in PV;unfold ArithmeticFiniteSetActions.capacity in PV;cbn [rename_term] in PV;rewrite ArithmeticPullbackBounds.limit_rename in PV.
 pose proof (renaming _ _ Datatypes.S BY) as PY;cbn [rename_formula] in PY;unfold ArithmeticFiniteSetActions.capacity in PY;cbn [rename_term] in PY;rewrite ArithmeticPullbackBounds.limit_rename in PY.
 unfold ArithmeticTermNodesSyntax.result in HC;eapply ex_elim;[exact HC|].
 unfold shift_formula;rewrite ArithmeticConstructedPullbackSyntax.package_rename.
 eapply (finish _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term K) (shift_term D) (shift_term Q) (shift_term U) (shift_term V) (shift_term L) (shift_term E) (fun i=>shift_term (h i)) (fun i=>shift_term (k i)) (shift_term X) (shift_term Y) (shift_term Z) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term v) (Var 0));[apply under;exact PM|apply under;exact PI|apply under;exact PU|apply under;exact PV|apply under;exact PY|eapply and_right;eapply and_right;apply here].
Defined.

End ArithmeticConstructedPullbackValues.
