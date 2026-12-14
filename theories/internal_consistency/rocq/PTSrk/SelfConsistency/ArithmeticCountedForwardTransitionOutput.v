(** Construct the output common chain and its normal-step graph internally, then retain the bounded transition witnesses. No output model or carrier coherence is a premise of this constructor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticForwardTransitionBounds ArithmeticStandardChainSyntax ArithmeticForwardTransitionRebase ArithmeticForwardTransitionInput ArithmeticForwardTransitionSyntax ArithmeticCommonStandardChain ArithmeticFiniteSetActions ArithmeticNormalStepProgram.
From PTSrk.SelfConsistency Require Import ArithmeticCountedForwardTransitionSyntax ArithmeticStandardExtensionBudget.
Module ArithmeticCountedForwardTransitionOutput.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticForwardTransitionBounds.ArithmeticForwardTransitionBounds ArithmeticForwardTransitionInput.ArithmeticForwardTransitionInput.
Definition with_common G B R N H S X n t i c j u v U V Y R2 N2 H2 S2 s a b R3 N3 H3 S3
 (HP:derives G (prepared B R N H S X n t i c j u v))
 (HF:derives G (completed B n t i c v U V Y R2 N2 H2 S2 s a b))
 (HM:derives G (ArithmeticStandardChainSyntax.common (target B) R3 N3 H3 S3))
 (BR:derives G (Le R3 (storage B)))
 (BN:derives G (Le N3 (storage B)))
 (BH:derives G (Le H3 (storage B)))
 (BS:derives G (Le S3 (storage B)))
 (HK:derives G (Le b (ArithmeticStandardExtensionBudget.one_step u j))) : derives G (ArithmeticCountedForwardTransitionSyntax.package B n t i c j u).
Proof.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula] in PHK.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite prepared_rename in PHP;rewrite ?target_rename in PHP.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite completed_rename in PHF;rewrite ?target_rename in PHF.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;rewrite ?target_rename in PHM.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite storage_rename in PBR;rewrite ?target_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;rewrite storage_rename in PBN;rewrite ?target_rename in PBN.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite storage_rename in PBH;rewrite ?target_rename in PBH.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite storage_rename in PBS;rewrite ?target_rename in PBS.
 pose proof (ArithmeticNormalStepProgram.exists_model G (target B) N3 (Succ (target B))) as EX;unfold shift_term in EX;rewrite !target_rename in EX;cbn [rename_term] in EX;rewrite ?target_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite ArithmeticCountedForwardTransitionSyntax.package_rename.
 eapply (ArithmeticCountedForwardTransitionSyntax.introduce _ (shift_term B) (shift_term n) (shift_term t) (shift_term i) (shift_term c) (shift_term j) (shift_term u) (shift_term R3) (shift_term N3) (shift_term H3) (shift_term S3) (Var 0) (shift_term s) (shift_term v) (shift_term a) (shift_term b)).
 - apply under;exact PBR.
 - apply under;exact PBN.
 - apply under;exact PBH.
 - apply under;exact PBS.
 - match goal with |-derives (?F::?GG) _=>pose proof (and_left _ _ _ (here GG F)) as HZ end.
   assert (EC:shift_term (ArithmeticFiniteSetActions.capacity (Succ (target B)))=ArithmeticFiniteSetActions.capacity (Succ (target (shift_term B)))) by (unfold ArithmeticFiniteSetActions.capacity,shift_term;cbn [rename_term];rewrite target_rename;reflexivity).
   match type of HZ with derives ?C _=>pose proof (eq_rect _ (fun b=>derives C (Le (Var 0) b)) HZ _ EC) as HZ2 end.
   eapply transitive;[exact HZ2|apply extend_left].
 - apply and_intro;[|apply under;exact PHK].
   eapply (ArithmeticForwardTransitionRebase.rebase _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term i) (shift_term c) (shift_term j) (shift_term u) (shift_term v) (shift_term U) (shift_term V) (shift_term Y) (shift_term R2) (shift_term N2) (shift_term H2) (shift_term S2) (shift_term s) (shift_term a) (shift_term b) (shift_term R3) (shift_term N3) (shift_term H3) (shift_term S3) (Var 0));[apply under;exact PHP|apply under;exact PHF|apply under;exact PHM|eapply and_right;apply here].
Defined.
Definition construct G B R N H S X n t i c j u v U V Y R2 N2 H2 S2 s a b (HP:derives G (prepared B R N H S X n t i c j u v)) (HF:derives G (completed B n t i c v U V Y R2 N2 H2 S2 s a b))
 (HK:derives G (Le b (ArithmeticStandardExtensionBudget.one_step u j))) : derives G (ArithmeticCountedForwardTransitionSyntax.package B n t i c j u).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G _ HP) as PHP;unfold raise in PHP;rewrite prepared_rename in PHP.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G _ HF) as PHF;unfold raise in PHF;rewrite completed_rename in PHF.
 pose proof (ArithmeticCommonStandardChain.construct G (target B)) as EX;unfold ArithmeticCommonStandardChain.package in EX;unfold up in EX;rewrite target_rename in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX];unfold raise;rewrite ArithmeticCountedForwardTransitionSyntax.package_rename.
 eapply (with_common _ (up 4 B) (up 4 R) (up 4 N) (up 4 H) (up 4 S) (up 4 X) (up 4 n) (up 4 t) (up 4 i) (up 4 c) (up 4 j) (up 4 u) (up 4 v) (up 4 U) (up 4 V) (up 4 Y) (up 4 R2) (up 4 N2) (up 4 H2) (up 4 S2) (up 4 s) (up 4 a) (up 4 b) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHP|apply under;exact PHF|apply here| | | | |apply under;exact PHK].
 - pose proof (ArithmeticClauseAssignments.variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G 3 ltac:(lia)) as HB.
   unfold up in HB;unfold ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;rewrite target_rename in HB.
   eapply transitive;[apply under;exact HB|apply extend_left].
 - pose proof (ArithmeticClauseAssignments.variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G 2 ltac:(lia)) as HB.
   unfold up in HB;unfold ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;rewrite target_rename in HB.
   eapply transitive;[apply under;exact HB|apply extend_left].
 - pose proof (ArithmeticClauseAssignments.variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G 1 ltac:(lia)) as HB.
   unfold up in HB;unfold ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;rewrite target_rename in HB.
   eapply transitive;[apply under;exact HB|apply extend_left].
 - pose proof (ArithmeticClauseAssignments.variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ (target B))) G 0 ltac:(lia)) as HB.
   unfold up in HB;unfold ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;rewrite target_rename in HB.
   eapply transitive;[apply under;exact HB|apply extend_left].
Defined.

End ArithmeticCountedForwardTransitionOutput.
Print Assumptions ArithmeticCountedForwardTransitionOutput.construct.
