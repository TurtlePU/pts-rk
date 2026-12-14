(** Turn scoped selection into stopping or an actual bounded forward transition. Normal targets coincide by the shared-readback theorem; the positive branch constructs and exports its actual normal step before applying forward transport. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticForwardTransitionBounds ArithmeticForwardState ArithmeticForwardTransitionInput ArithmeticForwardTransitionExtraction ArithmeticForwardTransitionSyntax ArithmeticConstructedNormalChoiceSyntax ArithmeticNormalChoiceBounds ArithmeticNormalChoiceSyntax ArithmeticStandardChainSyntax ArithmeticNormalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticStandardNormalUnique ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticCountedModelCarrier.
Module ArithmeticForwardTransitionSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticForwardTransitionBounds.ArithmeticForwardTransitionBounds.
Definition normal_fact G B R N H S n t i c j u U V Q op xs (HS:derives G (ArithmeticForwardState.state (align B) R N H S n t i c j u)) (HC:derives G (ArithmeticConstructedNormalChoiceSyntax.point B n u U V Q)) (HF:derives G (ArithmeticNormalizedFacts.fact V (Succ (ArithmeticNormalChoiceBounds.limit B)) op xs)) : derives G (ArithmeticNormalizedFacts.fact N (Succ (align B)) op xs).
Proof.
 pose proof (ArithmeticForwardState.models G (align B) R N H S n t i c j u HS) as HM.
 pose proof (ArithmeticStandardChainSyntax.original G (align B) (align B) (align B) (align B) R N H S HM) as MR.
 pose proof (ArithmeticStandardChainSyntax.normal G (align B) (align B) (align B) (align B) R N H S HM) as MN.
 eapply ArithmeticRelativeModelCarrier.two_model_fact;[apply choice_normal_in_align|apply choice_syntax_in_align|eapply and_left;exact HC|exact MR|eapply and_left;eapply and_right;exact HC|exact MN|exact HF].
Defined.
Definition step_fact G B R N H S n t i c j u U V Q X v (HS:derives G (ArithmeticForwardState.state (align B) R N H S n t i c j u)) (HC:derives G (ArithmeticConstructedNormalChoiceSyntax.point B n u U V Q)) (MX:derives G (ArithmeticNormalStepProgram.model (align B) N (Succ (align B)) X)) (HF:derives G (ArithmeticNormalStepProgram.fact (ArithmeticNormalChoiceBounds.limit B) Q ArithmeticNormalStepProgram.Step [n;u;v])) : derives G (ArithmeticNormalStepProgram.fact (align B) X ArithmeticNormalStepProgram.Step [n;u;v]).
Proof.
 pose proof (ArithmeticForwardState.models G (align B) R N H S n t i c j u HS) as HM.
 pose proof (ArithmeticStandardChainSyntax.original G (align B) (align B) (align B) (align B) R N H S HM) as MR.
 pose proof (ArithmeticStandardChainSyntax.normal G (align B) (align B) (align B) (align B) R N H S HM) as MN.
 eapply ArithmeticCountedModelCarrier.relative_fact.
 - apply choice_normal_in_align.
 - apply successor_monotone,choice_normal_in_align.
 - eapply ArithmeticRelativeModelCarrier.included_models;[apply choice_normal_in_align|apply successor_monotone,choice_syntax_in_align| |eapply and_left;eapply and_right;exact HC|exact MN].
   eapply ArithmeticModelCarrier.original_included;[apply choice_syntax_in_align|eapply and_left;exact HC|exact MR].
 - eapply and_left;eapply and_right;eapply and_right;exact HC.
 - exact MX.
 - exact HF.
Defined.
Definition with_step G B R N H S n t i c j u U V Q X v (HS:derives G (ArithmeticForwardState.state (align B) R N H S n t i c j u)) (HC:derives G (ArithmeticConstructedNormalChoiceSyntax.point B n u U V Q)) (MX:derives G (ArithmeticNormalStepProgram.model (align B) N (Succ (align B)) X)) (HF:derives G (ArithmeticNormalStepProgram.fact (ArithmeticNormalChoiceBounds.limit B) Q ArithmeticNormalStepProgram.Step [n;u;v])) : derives G (ArithmeticForwardTransitionSyntax.package B n t i c u).
Proof.
 eapply (ArithmeticForwardTransitionExtraction.construct G B R N H S X n t i c j u v).
 unfold ArithmeticForwardTransitionInput.prepared;apply and_intro;[exact HS|apply and_intro;[exact MX|exact (step_fact G B R N H S n t i c j u U V Q X v HS HC MX HF)]].
Defined.
Definition positive_value G B R N H S n t i c j u U V Q v (HS:derives G (ArithmeticForwardState.state (align B) R N H S n t i c j u)) (HC:derives G (ArithmeticConstructedNormalChoiceSyntax.point B n u U V Q)) (HF:derives G (ArithmeticNormalStepProgram.fact (ArithmeticNormalChoiceBounds.limit B) Q ArithmeticNormalStepProgram.Step [n;u;v])) : derives G (ArithmeticForwardTransitionSyntax.package B n t i c u).
Proof.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticForwardState.state_rename in PHS;cbn [rename_term map] in PHS;rewrite ?align_rename,?ArithmeticNormalChoiceBounds.limit_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite ArithmeticConstructedNormalChoiceSyntax.point_rename in PHC;cbn [rename_term map] in PHC;rewrite ?align_rename,?ArithmeticNormalChoiceBounds.limit_rename in PHC.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticNormalStepProgram.fact_rename in PHF;cbn [rename_term map] in PHF;rewrite ?align_rename,?ArithmeticNormalChoiceBounds.limit_rename in PHF.
 pose proof (ArithmeticNormalStepProgram.exists_model G (align B) N (Succ (align B))) as EX;unfold shift_term in EX;rewrite align_rename in EX;cbn [rename_term] in EX;rewrite ?align_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite ArithmeticForwardTransitionSyntax.package_rename.
 eapply (with_step _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term n) (shift_term t) (shift_term i) (shift_term c) (shift_term j) (shift_term u) (shift_term U) (shift_term V) (shift_term Q) (Var 0) (shift_term v));[apply under;exact PHS|apply under;exact PHC|eapply and_right;apply here|apply under;exact PHF].
Defined.
Definition positive G B R N H S n t i c j u U V Q (HS:derives G (ArithmeticForwardState.state (align B) R N H S n t i c j u)) (HC:derives G (ArithmeticConstructedNormalChoiceSyntax.point B n u U V Q)) (HF:derives G (ArithmeticNormalChoiceSyntax.positive B Q n u)) : derives G (ArithmeticForwardTransitionSyntax.package B n t i c u).
Proof.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticForwardState.state_rename in PHS;cbn [rename_term map] in PHS;rewrite ?align_rename,?ArithmeticNormalChoiceBounds.limit_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite ArithmeticConstructedNormalChoiceSyntax.point_rename in PHC;cbn [rename_term map] in PHC;rewrite ?align_rename,?ArithmeticNormalChoiceBounds.limit_rename in PHC.
 unfold ArithmeticNormalChoiceSyntax.positive in HF;eapply ex_elim;[exact HF|];unfold shift_formula;rewrite ArithmeticForwardTransitionSyntax.package_rename.
 eapply (positive_value _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term n) (shift_term t) (shift_term i) (shift_term c) (shift_term j) (shift_term u) (shift_term U) (shift_term V) (shift_term Q) (Var 0));[apply under;exact PHS|apply under;exact PHC|eapply and_right;eapply and_right;apply here].
Defined.
Definition select G B R N H S n t i c j u U V Q (HS:derives G (ArithmeticForwardState.state (align B) R N H S n t i c j u)) (HC:derives G (ArithmeticConstructedNormalChoiceSyntax.point B n u U V Q)) : derives G (ArithmeticForwardTransitionSyntax.result B n t i c u).
Proof.
 pose proof (ArithmeticForwardState.models G (align B) R N H S n t i c j u HS) as HM.
 pose proof (ArithmeticStandardChainSyntax.original G (align B) (align B) (align B) (align B) R N H S HM) as MR.
 pose proof (ArithmeticStandardChainSyntax.normal G (align B) (align B) (align B) (align B) R N H S HM) as MN.
 assert (HF:derives G (ArithmeticNormalChoiceSyntax.result B V Q n u)) by (do 4 eapply and_right;exact HC).
 unfold ArithmeticNormalChoiceSyntax.result in HF;eapply or_elim;[exact HF| |].
 - apply or_left,symmetry.
   eapply (ArithmeticStandardNormalUnique.same_carrier _ (align B) R N H S n t i c j u).
   + apply under;exact MR.
   + apply under;exact MN.
   + apply under;exact (ArithmeticStandardChainSyntax.head G (align B) (align B) (align B) (align B) R N H S HM).
   + apply under;exact (ArithmeticStandardChainSyntax.standard G (align B) (align B) (align B) (align B) R N H S HM).
   + apply under;exact (ArithmeticForwardState.normal_path G (align B) R N H S n t i c j u HS).
   + apply under;exact (ArithmeticForwardState.other_path G (align B) R N H S n t i c j u HS).
   + apply under;exact (ArithmeticForwardState.normal_target G (align B) R N H S n t i c j u HS).
   + eapply (normal_fact _ B R N H S n t i c j u U V Q ArithmeticNormalizedProgram.Normal [n;u]);[apply under;exact HS|apply under;exact HC|apply here].
 - apply or_right;eapply (positive _ B R N H S n t i c j u U V Q);[apply under;exact HS|apply under;exact HC|apply here].
Defined.

End ArithmeticForwardTransitionSelection.
