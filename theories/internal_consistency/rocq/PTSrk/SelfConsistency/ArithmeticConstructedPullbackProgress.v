(** Construct genuine finite model certificates for quantitative pullback using the existing bounded model constructors. Auxiliary tables are eliminated; no semantic correctness or node-count premise is introduced. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedPullbackSyntax ArithmeticConstructedNormalStepInput ArithmeticModelTelescope ArithmeticCountedModelSyntax ArithmeticCountedModelBridge ArithmeticStandardExtensionModels ArithmeticPullbackBounds ArithmeticStandardProgressBounds ArithmeticNormalStepProgram ArithmeticOriginalStepProgram ArithmeticFiniteSetActions ArithmeticConstructedPullbackSource.
Module ArithmeticConstructedPullbackProgress.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticModelTelescope.ArithmeticModelTelescope ArithmeticConstructedPullbackSyntax.ArithmeticConstructedPullbackSyntax ArithmeticConstructedNormalStepInput.ArithmeticConstructedNormalStepInput.
Definition with_progress_standard G B R N H S X n t j u v f g K D
 (HI:derives G (inputs B R N H S X n t j u v))
 (Mf:derives G (ArithmeticCountedModelSyntax.point B f))
 (Mg:derives G (ArithmeticStandardExtensionModels.point B f g))
 (MK:derives G (certificate (Head (ArithmeticStandardProgressBounds.limit B) N B) K))
 (MD:derives G (certificate (Standard (ArithmeticStandardProgressBounds.limit B) K (ArithmeticStandardProgressBounds.limit B)) D))
 : derives G (package B n t j u v).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PHI.
 rewrite inputs_rename in PHI.
 repeat progress (cbn [map_request rename_term] in PHI;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PHI).
 pose proof (renaming _ _ Datatypes.S Mf) as PMf.
 rewrite ArithmeticCountedModelSyntax.point_rename in PMf.
 repeat progress (cbn [map_request rename_term] in PMf;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMf).
 pose proof (renaming _ _ Datatypes.S Mg) as PMg.
 rewrite ArithmeticStandardExtensionModels.point_rename in PMg.
 repeat progress (cbn [map_request rename_term] in PMg;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMg).
 pose proof (renaming _ _ Datatypes.S MK) as PMK.
 rewrite certificate_rename in PMK.
 repeat progress (cbn [map_request rename_term] in PMK;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMK).
 pose proof (renaming _ _ Datatypes.S MD) as PMD.
 rewrite certificate_rename in PMD.
 repeat progress (cbn [map_request rename_term] in PMD;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMD).
 pose proof (ArithmeticNormalStepProgram.exists_model G (ArithmeticStandardProgressBounds.limit B) N (Succ B)) as EX.
 unfold shift_term in EX;repeat progress (cbn [map_request rename_term] in EX;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in EX).
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply (ArithmeticConstructedPullbackSource.with_progress _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term v) (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term K) (shift_term D) (Var 0)).
 - apply under;exact PHI.
 - apply under;exact PMf.
 - apply under;exact PMg.
 - apply under;exact PMK.
 - apply under;exact PMD.
 - eapply and_right;apply here.
Defined.
Definition with_progress_head G B R N H S X n t j u v f g K
 (HI:derives G (inputs B R N H S X n t j u v))
 (Mf:derives G (ArithmeticCountedModelSyntax.point B f))
 (Mg:derives G (ArithmeticStandardExtensionModels.point B f g))
 (MK:derives G (certificate (Head (ArithmeticStandardProgressBounds.limit B) N B) K))
 : derives G (package B n t j u v).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PHI.
 rewrite inputs_rename in PHI.
 repeat progress (cbn [map_request rename_term] in PHI;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PHI).
 pose proof (renaming _ _ Datatypes.S Mf) as PMf.
 rewrite ArithmeticCountedModelSyntax.point_rename in PMf.
 repeat progress (cbn [map_request rename_term] in PMf;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMf).
 pose proof (renaming _ _ Datatypes.S Mg) as PMg.
 rewrite ArithmeticStandardExtensionModels.point_rename in PMg.
 repeat progress (cbn [map_request rename_term] in PMg;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMg).
 pose proof (renaming _ _ Datatypes.S MK) as PMK.
 rewrite certificate_rename in PMK.
 repeat progress (cbn [map_request rename_term] in PMK;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMK).
 pose proof (ArithmeticModelTelescope.exists_model G (Standard (ArithmeticStandardProgressBounds.limit B) K (ArithmeticStandardProgressBounds.limit B))) as EX.
 unfold shift_term in EX;repeat progress (cbn [map_request rename_term] in EX;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in EX).
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply (with_progress_standard _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term v) (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term K) (Var 0)).
 - apply under;exact PHI.
 - apply under;exact PMf.
 - apply under;exact PMg.
 - apply under;exact PMK.
 - eapply and_right;apply here.
Defined.
Definition with_small G B R N H S X n t j u v f g
 (HI:derives G (inputs B R N H S X n t j u v))
 (Mf:derives G (ArithmeticCountedModelSyntax.point B f))
 (Mg:derives G (ArithmeticStandardExtensionModels.point B f g))
 : derives G (package B n t j u v).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PHI.
 rewrite inputs_rename in PHI.
 repeat progress (cbn [map_request rename_term] in PHI;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PHI).
 pose proof (renaming _ _ Datatypes.S Mf) as PMf.
 rewrite ArithmeticCountedModelSyntax.point_rename in PMf.
 repeat progress (cbn [map_request rename_term] in PMf;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMf).
 pose proof (renaming _ _ Datatypes.S Mg) as PMg.
 rewrite ArithmeticStandardExtensionModels.point_rename in PMg.
 repeat progress (cbn [map_request rename_term] in PMg;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMg).
 pose proof (ArithmeticModelTelescope.exists_model G (Head (ArithmeticStandardProgressBounds.limit B) N B)) as EX.
 unfold shift_term in EX;repeat progress (cbn [map_request rename_term] in EX;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in EX).
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply (with_progress_head _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term v) (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (Var 0)).
 - apply under;exact PHI.
 - apply under;exact PMf.
 - apply under;exact PMg.
 - eapply and_right;apply here.
Defined.

End ArithmeticConstructedPullbackProgress.
