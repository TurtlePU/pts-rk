(** Lift a recursively obtained child pullback, retaining its exact bounded continuation witness. The two witness eliminations share the original fixed models and the parent structural budget. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackNodeInput ArithmeticPullbackBounds ArithmeticPullbackSyntax ArithmeticPullbackJoin ArithmeticPullbackRebuild ArithmeticPullbackWitnesses ArithmeticNormalStepProgram ArithmeticStandardProgram ArithmeticStandardExtensionBounds ArithmeticStandardExtensionBudget ArithmeticStandardCongruenceSyntax.
Module ArithmeticPullbackChild.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup ArithmeticStandardCongruenceSyntax.ArithmeticStandardCongruenceSyntax.
Definition with_point G q side B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j za zb s
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs q B R H S X (f 22) n t e x y (output q side x y v) p a b h0 i j))
 (HC:derives G (Eq p (Succ (Add za zb))))
 (HG:derives G (ArithmeticPullbackJoin.guard q side (ArithmeticPullbackBounds.limit B) V Y n a))
 (HP:derives G (ArithmeticPullbackSyntax.point B Y (k 6) (child_context q side n) (child side a b) (child side x y) v (child_count side za zb) (child_count side i j) s)) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (binary (tag q) x y) (output q side x y v) p e).
Proof.
 pose proof (ArithmeticPullbackWitnesses.envelope G B Y (k 6) (child_context q side n) (child side a b) (child side x y) v (child_count side za zb) (child_count side i j) s HP) as HO.
 pose proof (ArithmeticPullbackWitnesses.step G B Y (k 6) (child_context q side n) (child side a b) (child side x y) v (child_count side za zb) (child_count side i j) s HP) as HS.
 pose proof (ArithmeticPullbackWitnesses.continuation G B Y (k 6) (child_context q side n) (child side a b) (child side x y) v (child_count side za zb) (child_count side i j) s HP) as HF.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite models_rename in PHM;cbn [rename_formula rename_term map] in PHM.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite ArithmeticPullbackNodeInput.inputs_rename,output_rename in PHI;cbn [rename_formula rename_term map] in PHI.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula rename_term map] in PHC.
 pose proof (renaming _ _ Datatypes.S HG) as PHG;rewrite ArithmeticPullbackJoin.guard_rename,ArithmeticPullbackBounds.limit_rename in PHG;cbn [rename_formula rename_term map] in PHG.
 pose proof (renaming _ _ Datatypes.S HO) as PHO;rewrite ArithmeticPullbackBounds.output_rename,child_context_rename,child_rename in PHO;cbn [rename_formula rename_term map] in PHO.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticNormalStepProgram.fact_rename,ArithmeticPullbackBounds.limit_rename in PHS;cbn [rename_formula rename_term map] in PHS.
 rewrite child_context_rename,child_rename in PHS.
 rewrite ArithmeticPullbackWitnesses.continuation_expanded in HF;eapply ex_elim;[exact HF|].
 unfold shift_formula;rewrite ArithmeticPullbackSyntax.result_rename,binary_rename,output_rename.
 eapply (ArithmeticPullbackRebuild.value _ q side (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (fun z=>shift_term (f z)) (fun z=>shift_term (g z)) (shift_term K) (shift_term D) (shift_term Q) (shift_term U) (shift_term V) (shift_term L) (shift_term E) (fun z=>shift_term (h z)) (fun z=>shift_term (k z)) (shift_term X) (shift_term Y) (shift_term Z) (shift_term n) (shift_term t) (shift_term e) (shift_term x) (shift_term y) (shift_term v) (shift_term p) (shift_term a) (shift_term b) (shift_term h0) (shift_term i) (shift_term j) (shift_term za) (shift_term zb) (shift_term s) (Var 0));
 [apply under;exact PHM|apply under;exact PHI|apply under;exact PHC|apply under;exact PHG|apply under;exact PHO|apply under;exact PHS| |].
 - match goal with |-derives (?A::?GG) _=>pose proof (and_left _ _ _ (here GG A)) as HH end.
   unfold shift_term in HH |- *;rewrite ?ArithmeticStandardExtensionBudget.one_step_rename,?child_count_rename in HH |- *;exact HH.
 - match goal with |-derives (?A::?GG) _=>pose proof (and_right _ _ _ (here GG A)) as HH end.
   unfold shift_term in HH |- *;rewrite ?child_context_rename in HH |- *;exact HH.
Defined.
Definition transport G q side B R N H S f g K D Q U V L E h k X Y Z n t e x y v p a b h0 i j za zb
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackNodeInput.inputs q B R H S X (f 22) n t e x y (output q side x y v) p a b h0 i j))
 (HC:derives G (Eq p (Succ (Add za zb))))
 (HG:derives G (ArithmeticPullbackJoin.guard q side (ArithmeticPullbackBounds.limit B) V Y n a))
 (HP:derives G (ArithmeticPullbackSyntax.result B Y (k 6) (child_context q side n) (child side a b) (child side x y) v (child_count side za zb) (child_count side i j))) : derives G (ArithmeticPullbackSyntax.result B Y (k 6) n t (binary (tag q) x y) (output q side x y v) p e).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite models_rename in PHM;cbn [rename_formula rename_term map] in PHM.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite ArithmeticPullbackNodeInput.inputs_rename,output_rename in PHI;cbn [rename_formula rename_term map] in PHI.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula rename_term map] in PHC.
 pose proof (renaming _ _ Datatypes.S HG) as PHG;rewrite ArithmeticPullbackJoin.guard_rename,ArithmeticPullbackBounds.limit_rename in PHG;cbn [rename_formula rename_term map] in PHG.
 rewrite ArithmeticPullbackSyntax.result_expanded in HP;eapply ex_elim;[exact HP|].
 unfold shift_formula;rewrite ArithmeticPullbackSyntax.result_rename,binary_rename,output_rename.
 eapply (with_point _ q side (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (fun z=>shift_term (f z)) (fun z=>shift_term (g z)) (shift_term K) (shift_term D) (shift_term Q) (shift_term U) (shift_term V) (shift_term L) (shift_term E) (fun z=>shift_term (h z)) (fun z=>shift_term (k z)) (shift_term X) (shift_term Y) (shift_term Z) (shift_term n) (shift_term t) (shift_term e) (shift_term x) (shift_term y) (shift_term v) (shift_term p) (shift_term a) (shift_term b) (shift_term h0) (shift_term i) (shift_term j) (shift_term za) (shift_term zb) (Var 0));
 [apply under;exact PHM|apply under;exact PHI|apply under;exact PHC|apply under;exact PHG|].
 match goal with |-derives (?A::?GG) _=>pose proof (and_right _ _ _ (here GG A)) as HH end.
 unfold shift_term in HH |- *;rewrite ?child_context_rename,?child_rename,?child_count_rename in HH |- *;exact HH.
Defined.

End ArithmeticPullbackChild.
