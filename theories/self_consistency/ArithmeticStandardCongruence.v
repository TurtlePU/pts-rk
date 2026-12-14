(** Derive all six annotated Standard congruence cases from one generic child interface. Exact original head counts and unchanged paths are included in fixed output models; the parent count is bounded by one plus structural nodes times the original count. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardCongruenceSyntax ArithmeticStandardExtensionSetup ArithmeticStandardExtensionModels ArithmeticStandardExtensionBounds ArithmeticAfterStepCarrier ArithmeticStandardViews ArithmeticStandardConstructors ArithmeticStandardProgram ArithmeticStandardBoundedPrefix ArithmeticStandardExtensionBudget.
Module ArithmeticStandardCongruence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardExtensionBounds.ArithmeticStandardExtensionBounds ArithmeticStandardExtensionSetup.ArithmeticStandardExtensionSetup ArithmeticStandardCongruenceSyntax.ArithmeticStandardCongruenceSyntax.
Definition budget G q side B H S n t e c d a b h i j p z x r (HI:derives G (inputs q side B H S n t e c d a b h i j p z x))
 (HR:derives G (Le r (ArithmeticStandardExtensionBudget.one_step z (child_count side i j)))) :
 derives G (Le (count side h i j r) (ArithmeticStandardExtensionBudget.one_step p e)).
Proof.
 pose proof (and_left _ _ _ (view G q side B H S n t e c d a b h i j p z x HI)) as E.
 eapply transitive.
 - destruct side;[exact (ArithmeticStandardExtensionBudget.node_left G h i j z p r (parent_positive G q true B H S n t e c d a b h i j p z x HI) (child_bound G q true B H S n t e c d a b h i j p z x HI) HR)|exact (ArithmeticStandardExtensionBudget.node_right G h i j z p r (parent_positive G q false B H S n t e c d a b h i j p z x HI) (child_bound G q false B H S n t e c d a b h i j p z x HI) HR)].
 - apply ArithmeticStandardExtensionBudget.one_step_monotone;[apply reflexive|eapply right_equality;[apply symmetry;exact E|apply reflexive]].
Defined.
Definition with_count G q side B R N H S f g n t e c d a b h i j p z x r
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs q side B H S n t e c d a b h i j p z x))
 (HR:derives G (Le r (ArithmeticStandardExtensionBudget.one_step z (child_count side i j))))
 (HX:derives G (ArithmeticStandardProgram.fact (final_standard B) (g 6) (child_context q side n) (child side a b) r x)) :
 derives G (result q side B g n t e c d p x).
Proof.
 pose proof (view G q side B H S n t e c d a b h i j p z x HI) as V.
 pose proof (and_left _ _ _ (and_right _ _ _ V)) as PA.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ V))) as PB.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ V))) as HH.
 pose proof (budget G q side B H S n t e c d a b h i j p z x r HI HR) as BC.
 assert (BQ:derives G (Le (ArithmeticStandardProgram.query n t (count side h i j r) (output q side c d x)) (final_standard B))).
 { eapply ArithmeticAfterStepCarrier.result_query;[apply reflects;exact (field_bound G H (Succ B) Context [n;t;h;binary (tag q) a b] 0 HH)|apply reflects;exact (field_bound G H (Succ B) Context [n;t;h;binary (tag q) a b] 1 HH)|exact (output_bound G q side B H S n t e c d a b h i j p z x HI)|exact (parent_bound G q side B H S n t e c d a b h i j p z x HI)|exact (count_bound G q side B H S n t e c d a b h i j p z x HI)|exact BC]. }
 unfold result;eapply ArithmeticStandardBoundedPrefix.introduce;[exact BC|].
 pose proof (ArithmeticStandardExtensionModels.model_at G B f g 6 ltac:(lia) (extension G B R N H S f g HM)) as MS.
 pose proof (final_head G B R N H S f g n t h (binary (tag q) a b) HM HH) as HP.
 destruct side.
 - eapply (ArithmeticStandardConstructors.binary_intro G (final_standard B) (g 5) (Succ (final_path B)) (g 6) q (match q with PiNode=>2|LamNode=>3|AppNode=>4 end) n t h r j a b x d);
 [destruct q;reflexivity|exact MS|exact HX|exact (ArithmeticAfterStepCarrier.standard_export G B R N H S f g (next q n) b j d HM PB)|exact HP|exact BQ].
 - eapply (ArithmeticStandardConstructors.binary_intro G (final_standard B) (g 5) (Succ (final_path B)) (g 6) q (match q with PiNode=>2|LamNode=>3|AppNode=>4 end) n t h i r a b c x);
 [destruct q;reflexivity|exact MS|exact (ArithmeticAfterStepCarrier.standard_export G B R N H S f g n a i c HM PA)|exact HX|exact HP|exact BQ].
Defined.
Definition combine G q side B R N H S f g n t e c d a b h i j p z x
 (HM:derives G (models B R N H S f g)) (HI:derives G (inputs q side B H S n t e c d a b h i j p z x))
 (HX:derives G (recursive q side B g n a b i j z x)) : derives G (result q side B g n t e c d p x).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 unfold recursive,ArithmeticStandardBoundedPrefix.result in HX;eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite result_rename.
 eapply (with_count _ q side (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (fun k=>shift_term (f k)) (fun k=>shift_term (g k)) (shift_term n) (shift_term t) (shift_term e) (shift_term c) (shift_term d) (shift_term a) (shift_term b) (shift_term h) (shift_term i) (shift_term j) (shift_term p) (shift_term z) (shift_term x) (Var 0));[apply under;exact PM|apply under;exact PI| |].
 - unfold shift_term;rewrite <-child_count_rename;exact (and_left _ _ _ (here _ _)).
 - unfold shift_term;rewrite <-child_context_rename,<-child_rename,<-final_standard_rename;exact (and_right _ _ _ (here _ _)).
Defined.

End ArithmeticStandardCongruence.
