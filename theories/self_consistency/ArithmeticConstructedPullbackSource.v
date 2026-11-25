(** Construct genuine finite model certificates for quantitative pullback using the existing bounded model constructors. Auxiliary tables are eliminated; no semantic correctness or node-count premise is introduced. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedPullbackSyntax ArithmeticConstructedNormalStepInput ArithmeticModelTelescope ArithmeticCountedModelSyntax ArithmeticCountedModelBridge ArithmeticStandardExtensionModels ArithmeticPullbackBounds ArithmeticStandardProgressBounds ArithmeticNormalStepProgram ArithmeticOriginalStepProgram ArithmeticFiniteSetActions ArithmeticConstructedPullbackModels.
Module ArithmeticConstructedPullbackSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticModelTelescope.ArithmeticModelTelescope ArithmeticConstructedPullbackSyntax.ArithmeticConstructedPullbackSyntax ArithmeticConstructedNormalStepInput.ArithmeticConstructedNormalStepInput.
Definition with_head G B R N H S X n t j u v f g K D Q U V L
 (HI:derives G (inputs B R N H S X n t j u v))
 (Mf:derives G (ArithmeticCountedModelSyntax.point B f))
 (Mg:derives G (ArithmeticStandardExtensionModels.point B f g))
 (MK:derives G (certificate (Head (ArithmeticStandardProgressBounds.limit B) N B) K))
 (MD:derives G (certificate (Standard (ArithmeticStandardProgressBounds.limit B) K (ArithmeticStandardProgressBounds.limit B)) D))
 (MQ:derives G (ArithmeticNormalStepProgram.model (ArithmeticStandardProgressBounds.limit B) N (Succ B) Q))
 (BU:derives G (Le U (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 (MU:derives G (certificate (Original (ArithmeticPullbackBounds.limit B)) U))
 (BV:derives G (Le V (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 (MV:derives G (certificate (Normalized (ArithmeticPullbackBounds.limit B) U (ArithmeticPullbackBounds.limit B)) V))
 (ML:derives G (certificate (Head (ArithmeticPullbackBounds.limit B) V (ArithmeticPullbackBounds.limit B)) L))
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
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ.
 rewrite ArithmeticNormalStepProgram.model_rename in PMQ.
 repeat progress (cbn [map_request rename_term] in PMQ;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMQ).
 pose proof (renaming _ _ Datatypes.S BU) as PBU.
 unfold ArithmeticFiniteSetActions.capacity in PBU;cbn [rename_formula rename_term] in PBU.
 repeat progress (cbn [map_request rename_term] in PBU;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PBU).
 pose proof (renaming _ _ Datatypes.S MU) as PMU.
 rewrite certificate_rename in PMU.
 repeat progress (cbn [map_request rename_term] in PMU;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMU).
 pose proof (renaming _ _ Datatypes.S BV) as PBV.
 unfold ArithmeticFiniteSetActions.capacity in PBV;cbn [rename_formula rename_term] in PBV.
 repeat progress (cbn [map_request rename_term] in PBV;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PBV).
 pose proof (renaming _ _ Datatypes.S MV) as PMV.
 rewrite certificate_rename in PMV.
 repeat progress (cbn [map_request rename_term] in PMV;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMV).
 pose proof (renaming _ _ Datatypes.S ML) as PML.
 rewrite certificate_rename in PML.
 repeat progress (cbn [map_request rename_term] in PML;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PML).
 pose proof (ArithmeticModelTelescope.exists_model G (Standard (ArithmeticPullbackBounds.limit B) L (ArithmeticPullbackBounds.limit B))) as EX.
 unfold shift_term in EX;repeat progress (cbn [map_request rename_term] in EX;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in EX).
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply (ArithmeticConstructedPullbackModels.with_source _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term v) (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term K) (shift_term D) (shift_term Q) (shift_term U) (shift_term V) (shift_term L) (Var 0)).
 - apply under;exact PHI.
 - apply under;exact PMf.
 - apply under;exact PMg.
 - apply under;exact PMK.
 - apply under;exact PMD.
 - apply under;exact PMQ.
 - apply under;exact PBU.
 - apply under;exact PMU.
 - apply under;exact PBV.
 - apply under;exact PMV.
 - apply under;exact PML.
 - eapply and_right;apply here.
Defined.
Definition with_normal G B R N H S X n t j u v f g K D Q U V
 (HI:derives G (inputs B R N H S X n t j u v))
 (Mf:derives G (ArithmeticCountedModelSyntax.point B f))
 (Mg:derives G (ArithmeticStandardExtensionModels.point B f g))
 (MK:derives G (certificate (Head (ArithmeticStandardProgressBounds.limit B) N B) K))
 (MD:derives G (certificate (Standard (ArithmeticStandardProgressBounds.limit B) K (ArithmeticStandardProgressBounds.limit B)) D))
 (MQ:derives G (ArithmeticNormalStepProgram.model (ArithmeticStandardProgressBounds.limit B) N (Succ B) Q))
 (BU:derives G (Le U (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 (MU:derives G (certificate (Original (ArithmeticPullbackBounds.limit B)) U))
 (BV:derives G (Le V (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 (MV:derives G (certificate (Normalized (ArithmeticPullbackBounds.limit B) U (ArithmeticPullbackBounds.limit B)) V))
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
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ.
 rewrite ArithmeticNormalStepProgram.model_rename in PMQ.
 repeat progress (cbn [map_request rename_term] in PMQ;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMQ).
 pose proof (renaming _ _ Datatypes.S BU) as PBU.
 unfold ArithmeticFiniteSetActions.capacity in PBU;cbn [rename_formula rename_term] in PBU.
 repeat progress (cbn [map_request rename_term] in PBU;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PBU).
 pose proof (renaming _ _ Datatypes.S MU) as PMU.
 rewrite certificate_rename in PMU.
 repeat progress (cbn [map_request rename_term] in PMU;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMU).
 pose proof (renaming _ _ Datatypes.S BV) as PBV.
 unfold ArithmeticFiniteSetActions.capacity in PBV;cbn [rename_formula rename_term] in PBV.
 repeat progress (cbn [map_request rename_term] in PBV;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PBV).
 pose proof (renaming _ _ Datatypes.S MV) as PMV.
 rewrite certificate_rename in PMV.
 repeat progress (cbn [map_request rename_term] in PMV;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMV).
 pose proof (ArithmeticModelTelescope.exists_model G (Head (ArithmeticPullbackBounds.limit B) V (ArithmeticPullbackBounds.limit B))) as EX.
 unfold shift_term in EX;repeat progress (cbn [map_request rename_term] in EX;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in EX).
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply (with_head _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term v) (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term K) (shift_term D) (shift_term Q) (shift_term U) (shift_term V) (Var 0)).
 - apply under;exact PHI.
 - apply under;exact PMf.
 - apply under;exact PMg.
 - apply under;exact PMK.
 - apply under;exact PMD.
 - apply under;exact PMQ.
 - apply under;exact PBU.
 - apply under;exact PMU.
 - apply under;exact PBV.
 - apply under;exact PMV.
 - eapply and_right;apply here.
Defined.
Definition with_original G B R N H S X n t j u v f g K D Q U
 (HI:derives G (inputs B R N H S X n t j u v))
 (Mf:derives G (ArithmeticCountedModelSyntax.point B f))
 (Mg:derives G (ArithmeticStandardExtensionModels.point B f g))
 (MK:derives G (certificate (Head (ArithmeticStandardProgressBounds.limit B) N B) K))
 (MD:derives G (certificate (Standard (ArithmeticStandardProgressBounds.limit B) K (ArithmeticStandardProgressBounds.limit B)) D))
 (MQ:derives G (ArithmeticNormalStepProgram.model (ArithmeticStandardProgressBounds.limit B) N (Succ B) Q))
 (BU:derives G (Le U (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 (MU:derives G (certificate (Original (ArithmeticPullbackBounds.limit B)) U))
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
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ.
 rewrite ArithmeticNormalStepProgram.model_rename in PMQ.
 repeat progress (cbn [map_request rename_term] in PMQ;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMQ).
 pose proof (renaming _ _ Datatypes.S BU) as PBU.
 unfold ArithmeticFiniteSetActions.capacity in PBU;cbn [rename_formula rename_term] in PBU.
 repeat progress (cbn [map_request rename_term] in PBU;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PBU).
 pose proof (renaming _ _ Datatypes.S MU) as PMU.
 rewrite certificate_rename in PMU.
 repeat progress (cbn [map_request rename_term] in PMU;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMU).
 pose proof (ArithmeticModelTelescope.exists_model G (Normalized (ArithmeticPullbackBounds.limit B) U (ArithmeticPullbackBounds.limit B))) as EX.
 unfold shift_term in EX;repeat progress (cbn [map_request rename_term] in EX;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in EX).
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply (with_normal _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term v) (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term K) (shift_term D) (shift_term Q) (shift_term U) (Var 0)).
 - apply under;exact PHI.
 - apply under;exact PMf.
 - apply under;exact PMg.
 - apply under;exact PMK.
 - apply under;exact PMD.
 - apply under;exact PMQ.
 - apply under;exact PBU.
 - apply under;exact PMU.
 - assert (EB:rename_term Datatypes.S (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))=ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit (shift_term B)))) by (unfold ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ArithmeticPullbackBounds.limit_rename;reflexivity).
   match goal with |-derives (?A0::?G0) _=>pose proof (and_left _ _ _ (here G0 A0)) as HB end.
   match type of HB with derives ?G0 _=>exact (eq_rect _ (fun bound=>derives G0 (Le (Var 0) bound)) HB _ EB) end.
 - eapply and_right;apply here.
Defined.
Definition with_progress G B R N H S X n t j u v f g K D Q
 (HI:derives G (inputs B R N H S X n t j u v))
 (Mf:derives G (ArithmeticCountedModelSyntax.point B f))
 (Mg:derives G (ArithmeticStandardExtensionModels.point B f g))
 (MK:derives G (certificate (Head (ArithmeticStandardProgressBounds.limit B) N B) K))
 (MD:derives G (certificate (Standard (ArithmeticStandardProgressBounds.limit B) K (ArithmeticStandardProgressBounds.limit B)) D))
 (MQ:derives G (ArithmeticNormalStepProgram.model (ArithmeticStandardProgressBounds.limit B) N (Succ B) Q))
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
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ.
 rewrite ArithmeticNormalStepProgram.model_rename in PMQ.
 repeat progress (cbn [map_request rename_term] in PMQ;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMQ).
 pose proof (ArithmeticModelTelescope.exists_model G (Original (ArithmeticPullbackBounds.limit B))) as EX.
 unfold shift_term in EX;repeat progress (cbn [map_request rename_term] in EX;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in EX).
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply (with_original _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term v) (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term K) (shift_term D) (shift_term Q) (Var 0)).
 - apply under;exact PHI.
 - apply under;exact PMf.
 - apply under;exact PMg.
 - apply under;exact PMK.
 - apply under;exact PMD.
 - apply under;exact PMQ.
 - assert (EB:rename_term Datatypes.S (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))=ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit (shift_term B)))) by (unfold ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ArithmeticPullbackBounds.limit_rename;reflexivity).
   match goal with |-derives (?A0::?G0) _=>pose proof (and_left _ _ _ (here G0 A0)) as HB end.
   match type of HB with derives ?G0 _=>exact (eq_rect _ (fun bound=>derives G0 (Le (Var 0) bound)) HB _ EB) end.
 - eapply and_right;apply here.
Defined.

End ArithmeticConstructedPullbackSource.
