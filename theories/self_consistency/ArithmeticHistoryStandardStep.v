(** Consume one actual normal step with the already proved constructed standardization. Construct a common output chain, preserve literal scope and retain the actual counted Standard path; no auxiliary models or node counts are assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticModelTelescope ArithmeticHistoryStandardBounds ArithmeticHistoryStandardSyntax ArithmeticConstructedNormalStepInput ArithmeticConstructedNormalStep ArithmeticConstructedContractSyntax ArithmeticStandardChainSyntax ArithmeticStandardChainTransport ArithmeticStandardExtensionBounds ArithmeticStandardProgram ArithmeticStandardBoundedPrefix ArithmeticNormalStepScope ArithmeticCommonStandardChain ArithmeticFiniteSetActions.
Module ArithmeticHistoryStandardStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticModelTelescope.ArithmeticModelTelescope ArithmeticHistoryStandardBounds.ArithmeticHistoryStandardBounds ArithmeticHistoryStandardSyntax.ArithmeticHistoryStandardSyntax ArithmeticConstructedNormalStepInput.ArithmeticConstructedNormalStepInput.
Definition with_common G B R N H S Q n t j s u R1 N1 H1 S1 a R2 N2 H2 S2
 (HI:derives G (inputs B R N H S Q n t j s u))
 (HM:derives G (ArithmeticStandardChainSyntax.chain (ArithmeticStandardExtensionBounds.final_common B) (ArithmeticStandardExtensionBounds.final_normal B) (ArithmeticStandardExtensionBounds.final_path B) (ArithmeticStandardExtensionBounds.final_standard B) R1 N1 H1 S1))
 (HP:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard B) S1 n t a u))
 (HN:derives G (ArithmeticStandardChainSyntax.common (target B) R2 N2 H2 S2))
 (BR:derives G (Le R2 (storage B)))
 (BN:derives G (Le N2 (storage B)))
 (BH:derives G (Le H2 (storage B)))
 (BS:derives G (Le S2 (storage B))) : derives G (package B n t u).
Proof.
 eapply (introduce G B n t u R2 N2 H2 S2 a);[exact BR|exact BN|exact BH|exact BS|].
 unfold point,state;apply and_intro;[exact HN|apply and_intro].
 - eapply (ArithmeticNormalStepScope.preserve G B R B N B Q (target B) R2 n s u).
   + exact (original_model G B R N H S Q n t j s u HI).
   + exact (normal_model G B R N H S Q n t j s u HI).
   + exact (step_model G B R N H S Q n t j s u HI).
   + exact (ArithmeticStandardChainSyntax.original G (target B) (target B) (target B) (target B) R2 N2 H2 S2 HN).
   + apply scope_bound.
   + exact (ArithmeticConstructedNormalStepInput.scope G B R N H S Q n t j s u HI).
   + exact (step G B R N H S Q n t j s u HI).
 - exact (ArithmeticStandardChainTransport.standard_fact G (ArithmeticStandardExtensionBounds.final_common B) (ArithmeticStandardExtensionBounds.final_normal B) (ArithmeticStandardExtensionBounds.final_path B) (ArithmeticStandardExtensionBounds.final_standard B) R1 N1 H1 S1 (target B) R2 N2 H2 S2 n t a u HM HN (final_covers G B) HP).
Defined.
Definition with_path G B R N H S Q n t j s u R1 N1 H1 S1 a
 (HI:derives G (inputs B R N H S Q n t j s u))
 (HM:derives G (ArithmeticStandardChainSyntax.chain (ArithmeticStandardExtensionBounds.final_common B) (ArithmeticStandardExtensionBounds.final_normal B) (ArithmeticStandardExtensionBounds.final_path B) (ArithmeticStandardExtensionBounds.final_standard B) R1 N1 H1 S1))
 (HP:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard B) S1 n t a u)) : derives G (package B n t u).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G _ HI) as PHI;unfold raise in PHI;rewrite inputs_rename in PHI;cbn [map_request rename_term] in PHI;rewrite ?ArithmeticStandardExtensionBounds.final_common_rename,?ArithmeticStandardExtensionBounds.final_normal_rename,?ArithmeticStandardExtensionBounds.final_path_rename,?ArithmeticStandardExtensionBounds.final_standard_rename in PHI.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G _ HM) as PHM;unfold raise in PHM;rewrite ArithmeticStandardChainSyntax.chain_rename in PHM;cbn [map_request rename_term] in PHM;rewrite ?ArithmeticStandardExtensionBounds.final_common_rename,?ArithmeticStandardExtensionBounds.final_normal_rename,?ArithmeticStandardExtensionBounds.final_path_rename,?ArithmeticStandardExtensionBounds.final_standard_rename in PHM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G _ HP) as PHP;unfold raise in PHP;rewrite ArithmeticStandardProgram.fact_rename in PHP;cbn [map_request rename_term] in PHP;rewrite ?ArithmeticStandardExtensionBounds.final_common_rename,?ArithmeticStandardExtensionBounds.final_normal_rename,?ArithmeticStandardExtensionBounds.final_path_rename,?ArithmeticStandardExtensionBounds.final_standard_rename in PHP.
 pose proof (ArithmeticCommonStandardChain.construct G (target B)) as EX;unfold ArithmeticCommonStandardChain.package in EX;unfold up in EX;rewrite target_rename in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX];unfold raise;rewrite package_rename.
 eapply (with_common _ (up 4 B) (up 4 R) (up 4 N) (up 4 H) (up 4 S) (up 4 Q) (up 4 n) (up 4 t) (up 4 j) (up 4 s) (up 4 u) (up 4 R1) (up 4 N1) (up 4 H1) (up 4 S1) (up 4 a) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHI|apply under;exact PHM|apply under;exact PHP|apply here| | | |].
 - pose proof (variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G 3 ltac:(lia)) as HB;unfold up,ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;rewrite target_rename in HB;eapply transitive;[apply under;exact HB|apply extend_left].
 - pose proof (variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G 2 ltac:(lia)) as HB;unfold up,ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;rewrite target_rename in HB;eapply transitive;[apply under;exact HB|apply extend_left].
 - pose proof (variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G 1 ltac:(lia)) as HB;unfold up,ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;rewrite target_rename in HB;eapply transitive;[apply under;exact HB|apply extend_left].
 - pose proof (variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G 0 ltac:(lia)) as HB;unfold up,ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;rewrite target_rename in HB;eapply transitive;[apply under;exact HB|apply extend_left].
Defined.
Definition with_point G B R N H S Q n t j s u R1 N1 H1 S1 T z (HI:derives G (inputs B R N H S Q n t j s u)) (HC:derives G (ArithmeticConstructedContractSyntax.point B n t j s u R1 N1 H1 S1 T z)) : derives G (package B n t u).
Proof.
 assert (HM:derives G (ArithmeticStandardChainSyntax.chain (ArithmeticStandardExtensionBounds.final_common B) (ArithmeticStandardExtensionBounds.final_normal B) (ArithmeticStandardExtensionBounds.final_path B) (ArithmeticStandardExtensionBounds.final_standard B) R1 N1 H1 S1)).
 { unfold ArithmeticStandardChainSyntax.chain.
  apply and_intro;[eapply and_left;exact HC|].
  apply and_intro;[eapply and_left;eapply and_right;exact HC|].
  apply and_intro;[eapply and_left;eapply and_right;eapply and_right;exact HC|].
  eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HC. }
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HC)))))) as HP.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite inputs_rename in PHI;cbn [map_request rename_term] in PHI;rewrite ?ArithmeticStandardExtensionBounds.final_common_rename,?ArithmeticStandardExtensionBounds.final_normal_rename,?ArithmeticStandardExtensionBounds.final_path_rename,?ArithmeticStandardExtensionBounds.final_standard_rename in PHI.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticStandardChainSyntax.chain_rename in PHM;cbn [map_request rename_term] in PHM;rewrite ?ArithmeticStandardExtensionBounds.final_common_rename,?ArithmeticStandardExtensionBounds.final_normal_rename,?ArithmeticStandardExtensionBounds.final_path_rename,?ArithmeticStandardExtensionBounds.final_standard_rename in PHM.
 unfold ArithmeticStandardBoundedPrefix.result in HP;unfold shift_term in HP;rewrite ArithmeticStandardExtensionBounds.final_standard_rename in HP.
 eapply ex_elim;[exact HP|];unfold shift_formula;rewrite package_rename.
 eapply (with_path _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term Q) (shift_term n) (shift_term t) (shift_term j) (shift_term s) (shift_term u) (shift_term R1) (shift_term N1) (shift_term H1) (shift_term S1) (Var 0));[apply under;exact PHI|apply under;exact PHM|eapply and_right;apply here].
Defined.
Definition construct G B R N H S Q n t j s u (HI:derives G (inputs B R N H S Q n t j s u)) : derives G (package B n t u).
Proof.
 pose proof (ArithmeticConstructedNormalStep.transport G B R N H S Q n t j s u HI) as EX.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 6 (ArithmeticConstructedContractSyntax.storage B) G _ HI) as PHI;unfold raise in PHI;rewrite inputs_rename in PHI;cbn [map_request rename_term] in PHI;rewrite ?ArithmeticStandardExtensionBounds.final_common_rename,?ArithmeticStandardExtensionBounds.final_normal_rename,?ArithmeticStandardExtensionBounds.final_path_rename,?ArithmeticStandardExtensionBounds.final_standard_rename in PHI.
 unfold ArithmeticConstructedContractSyntax.package in EX;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX];unfold raise;rewrite package_rename.
 eapply (with_point _ (up 6 B) (up 6 R) (up 6 N) (up 6 H) (up 6 S) (up 6 Q) (up 6 n) (up 6 t) (up 6 j) (up 6 s) (up 6 u) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHI|apply here].
Defined.

End ArithmeticHistoryStandardStep.
