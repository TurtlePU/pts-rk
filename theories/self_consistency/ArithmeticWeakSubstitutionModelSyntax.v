(** Bounded existential result containing both constructed target models and the original substituted weak step. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakSubstitutionSetup ArithmeticSubstitutionInterchangeModelBounds ArithmeticSubstitutionInterchangeModelSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNeutralTraceSetup ArithmeticHornModelSubstitution ArithmeticWitnessAssignments ArithmeticFiniteSetActions.
Module ArithmeticWeakSubstitutionModelSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakSubstitutionSetup.ArithmeticWeakSubstitutionSetup.
Definition original_limit:=ArithmeticSubstitutionInterchangeModelBounds.output.
Definition storage C:=Add (ArithmeticSubstitutionInterchangeModelSyntax.storage C) (ArithmeticFiniteSetActions.capacity (Succ (auxiliary_limit C))).
Lemma original_limit_rename C f : rename_term f (original_limit C)=original_limit (rename_term f C).
Proof. apply ArithmeticSubstitutionInterchangeModelBounds.output_rename. Qed.
Lemma original_limit_subst C f : subst_term f (original_limit C)=original_limit (subst_term f C).
Proof. apply ArithmeticSubstitutionInterchangeModelBounds.output_subst. Qed.
Lemma storage_rename C f : rename_term f (storage C)=storage (rename_term f C).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ArithmeticSubstitutionInterchangeModelSyntax.storage_rename,auxiliary_limit_rename;reflexivity. Qed.
Lemma storage_subst C f : subst_term f (storage C)=storage (subst_term f C).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite ArithmeticSubstitutionInterchangeModelSyntax.storage_subst,auxiliary_limit_subst;reflexivity. Qed.
Definition point C n a d b D T:=And (model (original_limit C) D (Succ (original_limit C)))
 (And (ArithmeticNormalizedFacts.model (auxiliary_limit C) D (Succ (original_limit C)) T (Succ (auxiliary_limit C)))
 (fact T (Succ (auxiliary_limit C)) (slot WeakTarget) [n;a;d;b])).
Definition result C n a d b:=exists_block 2 (storage C) (point (up 2 C) (up 2 n) (up 2 a) (up 2 d) (up 2 b) (Var 1) (Var 0)).
Lemma point_rename C n a d b D T f : rename_formula f (point C n a d b D T)=point (rename_term f C) (rename_term f n) (rename_term f a) (rename_term f d) (rename_term f b) (rename_term f D) (rename_term f T).
Proof.
 lazymatch goal with |- _ = ?rhs => change (And (rename_formula f (model (original_limit C) D (Succ (original_limit C))))
 (And (rename_formula f (ArithmeticNormalizedFacts.model (auxiliary_limit C) D (Succ (original_limit C)) T (Succ (auxiliary_limit C))))
 (rename_formula f (fact T (Succ (auxiliary_limit C)) (slot WeakTarget) [n;a;d;b]))) = rhs) end.
 rewrite model_rename,ArithmeticNormalizedFacts.model_rename,fact_rename;cbn [rename_term map];rewrite !original_limit_rename,!auxiliary_limit_rename;reflexivity. Qed.
Lemma point_subst C n a d b D T f : subst_formula f (point C n a d b D T)=point (subst_term f C) (subst_term f n) (subst_term f a) (subst_term f d) (subst_term f b) (subst_term f D) (subst_term f T).
Proof.
 lazymatch goal with |- _ = ?rhs => change (And (subst_formula f (model (original_limit C) D (Succ (original_limit C))))
 (And (subst_formula f (ArithmeticNormalizedFacts.model (auxiliary_limit C) D (Succ (original_limit C)) T (Succ (auxiliary_limit C))))
 (subst_formula f (fact T (Succ (auxiliary_limit C)) (slot WeakTarget) [n;a;d;b]))) = rhs) end.
 rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticNeutralTraceSetup.normalized_subst,fact_subst;cbn [subst_term map];rewrite !original_limit_subst,!auxiliary_limit_subst;reflexivity. Qed.
Lemma result_rename C n a d b f : rename_formula f (result C n a d b)=result (rename_term f C) (rename_term f n) (rename_term f a) (rename_term f d) (rename_term f b).
Proof. unfold result;rewrite block_rename,storage_rename,point_rename;cbn [rename_term];rewrite !up_rename;cbn [lift_many lift_rename];reflexivity. Qed.
Definition introduce G C n a d b D T
 (BD:derives G (Le D (ArithmeticSubstitutionInterchangeModelSyntax.storage C)))
 (BT:derives G (Le T (ArithmeticFiniteSetActions.capacity (Succ (auxiliary_limit C)))))
 (MD:derives G (model (original_limit C) D (Succ (original_limit C))))
 (MT:derives G (ArithmeticNormalizedFacts.model (auxiliary_limit C) D (Succ (original_limit C)) T (Succ (auxiliary_limit C))))
 (HF:derives G (fact T (Succ (auxiliary_limit C)) (slot WeakTarget) [n;a;d;b])) : derives G (result C n a d b).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>T|_=>D end)).
 - intros [|[|z]] Hz;try lia;eapply transitive;[exact BT|apply extend_left|exact BD|apply extend_right].
 - rewrite point_subst;cbn [subst_term];rewrite !assign_up;apply and_intro;[exact MD|apply and_intro;assumption]. Defined.

End ArithmeticWeakSubstitutionModelSyntax.
