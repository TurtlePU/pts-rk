(** Extract both continuation counts and the shared successor from the constructed forward theorem, then construct the complete bounded output transition. Original node-count certificates are used by that theorem; no node-count uniqueness lemma is required here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticForwardTransitionBounds ArithmeticForwardState ArithmeticForwardTransitionInput ArithmeticForwardTransitionOutput ArithmeticForwardTransitionSyntax ArithmeticModelTelescope ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticNormalStepProgram ArithmeticConstructedForwardStep ArithmeticConstructedForwardSyntax ArithmeticConstructedPullbackSyntax ArithmeticConstructedNormalStepInput ArithmeticForwardStepSyntax ArithmeticForwardDecreaseSyntax ArithmeticPullbackWitnesses ArithmeticStandardBoundedPrefix ArithmeticStandardExtensionBudget ArithmeticAfterStepSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticCountedForwardTransitionSyntax ArithmeticCountedForwardTransitionOutput ArithmeticTermNodesCodeBound.
From PTSrk.SelfConsistency Require Import ArithmeticCountedModelBounds ArithmeticPullbackBounds.
Module ArithmeticCountedForwardTransitionExtraction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticModelTelescope.ArithmeticModelTelescope ArithmeticForwardTransitionBounds.ArithmeticForwardTransitionBounds ArithmeticForwardTransitionInput.ArithmeticForwardTransitionInput.
Definition bridges B U V Y R2 N2 H2 S2:=And (certificate (Original (middle B)) U) (And (certificate (Normalized (middle B) U (middle B)) V) (And (ArithmeticNormalStepProgram.model (middle B) V (Succ (middle B)) Y) (ArithmeticStandardChainSyntax.chain (afinal B) (nfinal B) (hfinal B) (sfinal B) R2 N2 H2 S2))).
Lemma bridges_rename B U V Y R2 N2 H2 S2 f : rename_formula f (bridges B U V Y R2 N2 H2 S2)=bridges (rename_term f B) (rename_term f U) (rename_term f V) (rename_term f Y) (rename_term f R2) (rename_term f N2) (rename_term f H2) (rename_term f S2).
Proof. unfold bridges;cbn [rename_formula];rewrite !certificate_rename,ArithmeticNormalStepProgram.model_rename,ArithmeticStandardChainSyntax.chain_rename;cbn [map_request rename_term];rewrite !middle_rename,afinal_rename,nfinal_rename,hfinal_rename,sfinal_rename;reflexivity. Qed.
Lemma bridges_subst B U V Y R2 N2 H2 S2 f : subst_formula f (bridges B U V Y R2 N2 H2 S2)=bridges (subst_term f B) (subst_term f U) (subst_term f V) (subst_term f Y) (subst_term f R2) (subst_term f N2) (subst_term f H2) (subst_term f S2).
Proof. unfold bridges;cbn [subst_formula];rewrite !certificate_subst,ArithmeticNormalStepProgram.model_subst,ArithmeticStandardChainSyntax.chain_subst;cbn [map_request subst_term];rewrite !middle_subst,afinal_subst,nfinal_subst,hfinal_subst,sfinal_subst;reflexivity. Qed.
Lemma bridges_bounded B U V Y R2 N2 H2 S2 : bounded (bridges B U V Y R2 N2 H2 S2).
Proof. unfold bridges;do 2 (apply bounded_and;[apply certificate_bounded|]);apply bounded_and;[apply ArithmeticNormalStepProgram.model_bounded|apply ArithmeticStandardChainSyntax.chain_bounded]. Qed.
Definition finish G B R N H S X n t i c j u v U V Y R2 N2 H2 S2 s a b (HP:derives G (prepared B R N H S X n t i c j u v)) (HM:derives G (bridges B U V Y R2 N2 H2 S2)) (HS:derives G (ArithmeticNormalStepProgram.fact (middle B) Y ArithmeticNormalStepProgram.Step [n;t;s])) (HC:derives G (ArithmeticStandardProgram.fact (sfinal B) S2 n s a c)) (HU:derives G (ArithmeticStandardProgram.fact (sfinal B) S2 n s b v)) (HE:derives G (Eq i (Succ a))) (HK:derives G (Le b (ArithmeticStandardExtensionBudget.one_step u j))) : derives G (ArithmeticCountedForwardTransitionSyntax.package B n t i c j u).
Proof.
 eapply (ArithmeticCountedForwardTransitionOutput.construct G B R N H S X n t i c j u v U V Y R2 N2 H2 S2 s a b);[exact HP| |exact HK].
 unfold completed.
 apply and_intro;[eapply and_left;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[eapply and_right;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[exact HS|apply and_intro;[exact HC|apply and_intro;[exact HU|exact HE]]].
Defined.
Definition with_decrease G B R N H S X n t i c j u v U V Y R2 N2 H2 S2 s a d (HP:derives G (prepared B R N H S X n t i c j u v)) (HM:derives G (bridges B U V Y R2 N2 H2 S2)) (HS:derives G (ArithmeticNormalStepProgram.fact (middle B) Y ArithmeticNormalStepProgram.Step [n;t;s])) (HD:derives G (ArithmeticForwardDecreaseSyntax.point (align B) S2 n s i c a)) (HB:derives G (ArithmeticStandardBoundedPrefix.result (sfinal B) S2 n s v d)) (HDmax:derives G (Le d (ArithmeticStandardExtensionBudget.one_step u j))) : derives G (ArithmeticCountedForwardTransitionSyntax.package B n t i c j u).
Proof.
 pose proof (renaming _ _ Datatypes.S HDmax) as PMAX;cbn [rename_formula] in PMAX.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite prepared_rename in PHP;cbn [rename_term map] in PHP;rewrite ?middle_rename,?sfinal_rename,?align_rename in PHP.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite bridges_rename in PHM;cbn [rename_term map] in PHM;rewrite ?middle_rename,?sfinal_rename,?align_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticNormalStepProgram.fact_rename in PHS;cbn [rename_term map] in PHS;rewrite ?middle_rename,?sfinal_rename,?align_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;rewrite ArithmeticForwardDecreaseSyntax.point_rename in PHD;cbn [rename_term map] in PHD;rewrite ?middle_rename,?sfinal_rename,?align_rename in PHD.
 unfold ArithmeticStandardBoundedPrefix.result in HB;unfold shift_term in HB;rewrite sfinal_rename in HB.
 eapply ex_elim;[exact HB|];unfold shift_formula;rewrite ArithmeticCountedForwardTransitionSyntax.package_rename.
 eapply (finish _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term i) (shift_term c) (shift_term j) (shift_term u) (shift_term v) (shift_term U) (shift_term V) (shift_term Y) (shift_term R2) (shift_term N2) (shift_term H2) (shift_term S2) (shift_term s) (shift_term a) (Var 0));[apply under;exact PHP|apply under;exact PHM|apply under;exact PHS|eapply and_right;apply under;exact PHD|eapply and_right;apply here|eapply and_left;apply under;exact PHD|eapply transitive;[eapply and_left;apply here|apply under;exact PMAX]].
Defined.
Definition with_successor G B R N H S X n t i c j u v U V Y R2 N2 H2 S2 z s (HP:derives G (prepared B R N H S X n t i c j u v)) (HM:derives G (bridges B U V Y R2 N2 H2 S2)) (HF:derives G (ArithmeticForwardStepSyntax.point (align B) Y S2 n t u v c i j z s)) (HZ:derives G (Le z u)) : derives G (ArithmeticCountedForwardTransitionSyntax.package B n t i c j u).
Proof.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;cbn [rename_formula] in PHZ.
 pose proof (ArithmeticPullbackWitnesses.step G (align B) Y S2 n t u v z j s (and_left _ _ _ HF)) as HS.
 change (derives G (ArithmeticNormalStepProgram.fact (middle B) Y ArithmeticNormalStepProgram.Step [n;t;s])) in HS.
 pose proof (ArithmeticPullbackWitnesses.continuation G (align B) Y S2 n t u v z j s (and_left _ _ _ HF)) as HB.
 change (derives G (ArithmeticStandardBoundedPrefix.result (sfinal B) S2 n s v (ArithmeticStandardExtensionBudget.one_step z j))) in HB.
 pose proof (and_right _ _ _ HF) as HD.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite prepared_rename in PHP;cbn [rename_term map] in PHP;rewrite ?middle_rename,?sfinal_rename,?align_rename in PHP.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite bridges_rename in PHM;cbn [rename_term map] in PHM;rewrite ?middle_rename,?sfinal_rename,?align_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticNormalStepProgram.fact_rename in PHS;cbn [rename_term map] in PHS;rewrite ?middle_rename,?sfinal_rename,?align_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HB) as PHB;rewrite ArithmeticStandardBoundedPrefix.result_rename in PHB;cbn [rename_term map] in PHB;rewrite ?middle_rename,?sfinal_rename,?align_rename in PHB.
 unfold ArithmeticForwardDecreaseSyntax.result in HD;cbn [exists_block] in HD;unfold up in HD;rewrite align_rename in HD.
 eapply ex_elim;[exact HD|];unfold shift_formula;rewrite ArithmeticCountedForwardTransitionSyntax.package_rename.
 eapply (with_decrease _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term i) (shift_term c) (shift_term j) (shift_term u) (shift_term v) (shift_term U) (shift_term V) (shift_term Y) (shift_term R2) (shift_term N2) (shift_term H2) (shift_term S2) (shift_term s) (Var 0) (shift_term (ArithmeticStandardExtensionBudget.one_step z j))).
 - apply under;exact PHP.
 - apply under;exact PHM.
 - apply under;exact PHS.
 - eapply and_right;apply here.
 - apply under;exact PHB.
 - apply ArithmeticStandardExtensionBudget.one_step_monotone;[apply under;exact PHZ|apply reflexive].
Defined.
Definition with_result G B R N H S X n t i c j u v U V Y R2 N2 H2 S2 z (HP:derives G (prepared B R N H S X n t i c j u v)) (HM:derives G (bridges B U V Y R2 N2 H2 S2)) (HF:derives G (ArithmeticForwardStepSyntax.result (align B) Y S2 n t u v c i j z)) (HZ:derives G (Le z u)) : derives G (ArithmeticCountedForwardTransitionSyntax.package B n t i c j u).
Proof.
 pose proof (renaming _ _ Datatypes.S HZ) as PHZ;cbn [rename_formula] in PHZ.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite prepared_rename in PHP;cbn [rename_term map] in PHP;rewrite ?middle_rename,?sfinal_rename,?align_rename in PHP.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite bridges_rename in PHM;cbn [rename_term map] in PHM;rewrite ?middle_rename,?sfinal_rename,?align_rename in PHM.
 unfold ArithmeticForwardStepSyntax.result in HF;unfold shift_term in HF;rewrite align_rename in HF.
 eapply ex_elim;[exact HF|];unfold shift_formula;rewrite ArithmeticCountedForwardTransitionSyntax.package_rename.
 eapply (with_successor _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term i) (shift_term c) (shift_term j) (shift_term u) (shift_term v) (shift_term U) (shift_term V) (shift_term Y) (shift_term R2) (shift_term N2) (shift_term H2) (shift_term S2) (shift_term z) (Var 0));[apply under;exact PHP|apply under;exact PHM|eapply and_right;apply here|apply under;exact PHZ].
Defined.
Definition with_point G B R N H S X n t i c j u v U V Y R2 N2 H2 S2 T z (HP:derives G (prepared B R N H S X n t i c j u v)) (HF:derives G (ArithmeticConstructedForwardSyntax.point (align B) n t j u v i c U V Y R2 N2 H2 S2 T z)) : derives G (ArithmeticCountedForwardTransitionSyntax.package B n t i c j u).
Proof.
 eapply (with_result G B R N H S X n t i c j u v U V Y R2 N2 H2 S2 z);[exact HP| | |].
 - unfold bridges.
   apply and_intro;[eapply and_left;exact HF|].
   apply and_intro;[eapply and_left;eapply and_right;exact HF|].
   apply and_intro;[eapply and_left;eapply and_right;eapply and_right;exact HF|].
   unfold ArithmeticStandardChainSyntax.chain.
   apply and_intro;[eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HF|].
   apply and_intro;[eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HF|].
   apply and_intro;[eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HF|].
   eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HF.
 - eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HF.
 - eapply (ArithmeticTermNodesCodeBound.bound G (ArithmeticCountedModelBounds.nodes (ArithmeticPullbackBounds.limit (align B))) T u z).
   + eapply and_left;do 7 eapply and_right;exact HF.
   + eapply and_left;do 8 eapply and_right;exact HF.
Defined.
Definition construct G B R N H S X n t i c j u v (HP:derives G (prepared B R N H S X n t i c j u v)) : derives G (ArithmeticCountedForwardTransitionSyntax.package B n t i c j u).
Proof.
 pose proof (old_state G B R N H S X n t i c j u v HP) as HS0.
 pose proof (ArithmeticForwardState.models G (align B) R N H S n t i c j u HS0) as HM.
 assert (HI:derives G (ArithmeticConstructedNormalStepInput.inputs (align B) R N H S X n t j u v)).
 { unfold ArithmeticConstructedNormalStepInput.inputs.
   apply and_intro;[exact (ArithmeticStandardChainSyntax.original G (align B) (align B) (align B) (align B) R N H S HM)|].
   apply and_intro;[exact (ArithmeticStandardChainSyntax.normal G (align B) (align B) (align B) (align B) R N H S HM)|].
   apply and_intro;[exact (ArithmeticStandardChainSyntax.head G (align B) (align B) (align B) (align B) R N H S HM)|].
   apply and_intro;[exact (ArithmeticStandardChainSyntax.standard G (align B) (align B) (align B) (align B) R N H S HM)|].
   apply and_intro;[exact (old_step_model G B R N H S X n t i c j u v HP)|].
   apply and_intro;[exact (ArithmeticForwardState.scope G (align B) R N H S n t i c j u HS0)|].
   apply and_intro;[exact (old_step G B R N H S X n t i c j u v HP)|exact (ArithmeticForwardState.other_path G (align B) R N H S n t i c j u HS0)]. }
 pose proof (ArithmeticConstructedForwardStep.transport G (align B) R N H S X n t j u v i c HI (ArithmeticForwardState.normal_path G (align B) R N H S n t i c j u HS0) (ArithmeticForwardState.normal_target G (align B) R N H S n t i c j u HS0)) as EX.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticConstructedPullbackSyntax.storage (align B)) G _ HP) as PHP;unfold raise in PHP;rewrite prepared_rename in PHP.
 unfold ArithmeticConstructedForwardSyntax.package in EX;unfold up in EX;rewrite align_rename in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX];unfold raise;rewrite ArithmeticCountedForwardTransitionSyntax.package_rename.
 eapply (with_point _ (up 9 B) (up 9 R) (up 9 N) (up 9 H) (up 9 S) (up 9 X) (up 9 n) (up 9 t) (up 9 i) (up 9 c) (up 9 j) (up 9 u) (up 9 v) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHP|apply here].
Defined.

End ArithmeticCountedForwardTransitionExtraction.
Print Assumptions ArithmeticCountedForwardTransitionExtraction.construct.
