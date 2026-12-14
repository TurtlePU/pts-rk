(** Construct genuine finite model certificates for quantitative pullback using the existing bounded model constructors. Auxiliary tables are eliminated; no semantic correctness or node-count premise is introduced. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedPullbackSyntax ArithmeticConstructedNormalStepInput ArithmeticModelTelescope ArithmeticCountedModelSyntax ArithmeticCountedModelBridge ArithmeticStandardExtensionModels ArithmeticPullbackBounds ArithmeticStandardProgressBounds ArithmeticNormalStepProgram ArithmeticOriginalStepProgram ArithmeticFiniteSetActions ArithmeticConstructedPullbackValues ArithmeticPullbackSetup ArithmeticStandardProgressSetup ArithmeticStandardExtensionSetup.
Module ArithmeticConstructedPullbackModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticModelTelescope.ArithmeticModelTelescope ArithmeticConstructedPullbackSyntax.ArithmeticConstructedPullbackSyntax ArithmeticConstructedNormalStepInput.ArithmeticConstructedNormalStepInput.
Definition with_all G B R N H S X n t j u v f g K D Q U V L E h k Y Z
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
 (ME:derives G (certificate (Standard (ArithmeticPullbackBounds.limit B) L (ArithmeticPullbackBounds.limit B)) E))
 (Mh:derives G (ArithmeticCountedModelSyntax.point (ArithmeticPullbackBounds.limit B) h))
 (Mk:derives G (ArithmeticStandardExtensionModels.point (ArithmeticPullbackBounds.limit B) h k))
 (BY:derives G (Le Y (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 (MY:derives G (ArithmeticNormalStepProgram.model (ArithmeticPullbackBounds.limit B) V (Succ (ArithmeticPullbackBounds.limit B)) Y))
 (MZ:derives G (ArithmeticOriginalStepProgram.model (ArithmeticPullbackBounds.limit B) U (Succ (ArithmeticPullbackBounds.limit B)) Z))
 : derives G (package B n t j u v).
Proof.
 assert (HM:derives G (ArithmeticPullbackSetup.models B R N H S f g K D Q U V L E h k X Y Z)).
 { unfold ArithmeticPullbackSetup.models.
   apply and_intro.
   - unfold ArithmeticStandardExtensionSetup.models.
     apply and_intro;[exact (original_model G B R N H S X n t j u v HI)|].
     apply and_intro;[exact (normal_model G B R N H S X n t j u v HI)|].
     apply and_intro;[exact (head_model G B R N H S X n t j u v HI)|].
     apply and_intro;[exact (standard_model G B R N H S X n t j u v HI)|].
     apply and_intro;[exact Mf|exact Mg].
   - apply and_intro.
     + unfold ArithmeticStandardProgressSetup.models.
       apply and_intro;[exact (normal_model G B R N H S X n t j u v HI)|].
       apply and_intro;[exact (head_model G B R N H S X n t j u v HI)|].
       apply and_intro;[exact (standard_model G B R N H S X n t j u v HI)|].
       apply and_intro;[exact MK|apply and_intro;[exact MD|exact MQ]].
     + apply and_intro.
       * unfold ArithmeticStandardExtensionSetup.models.
         apply and_intro;[exact MU|].
         apply and_intro;[exact MV|].
         apply and_intro;[exact ML|].
         apply and_intro;[exact ME|].
         apply and_intro;[exact Mh|].
         exact Mk.
       * apply and_intro;[exact (step_model G B R N H S X n t j u v HI)|apply and_intro;[exact MY|exact MZ]].
 }
 exact (ArithmeticConstructedPullbackValues.with_models G B R N H S f g K D Q U V L E h k X Y Z n t j u v HM HI BU BV BY).
Defined.
Definition with_output G B R N H S X n t j u v f g K D Q U V L E h k Y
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
 (ME:derives G (certificate (Standard (ArithmeticPullbackBounds.limit B) L (ArithmeticPullbackBounds.limit B)) E))
 (Mh:derives G (ArithmeticCountedModelSyntax.point (ArithmeticPullbackBounds.limit B) h))
 (Mk:derives G (ArithmeticStandardExtensionModels.point (ArithmeticPullbackBounds.limit B) h k))
 (BY:derives G (Le Y (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))))
 (MY:derives G (ArithmeticNormalStepProgram.model (ArithmeticPullbackBounds.limit B) V (Succ (ArithmeticPullbackBounds.limit B)) Y))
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
 pose proof (renaming _ _ Datatypes.S ME) as PME.
 rewrite certificate_rename in PME.
 repeat progress (cbn [map_request rename_term] in PME;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PME).
 pose proof (renaming _ _ Datatypes.S Mh) as PMh.
 rewrite ArithmeticCountedModelSyntax.point_rename in PMh.
 repeat progress (cbn [map_request rename_term] in PMh;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMh).
 pose proof (renaming _ _ Datatypes.S Mk) as PMk.
 rewrite ArithmeticStandardExtensionModels.point_rename in PMk.
 repeat progress (cbn [map_request rename_term] in PMk;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMk).
 pose proof (renaming _ _ Datatypes.S BY) as PBY.
 unfold ArithmeticFiniteSetActions.capacity in PBY;cbn [rename_formula rename_term] in PBY.
 repeat progress (cbn [map_request rename_term] in PBY;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PBY).
 pose proof (renaming _ _ Datatypes.S MY) as PMY.
 rewrite ArithmeticNormalStepProgram.model_rename in PMY.
 repeat progress (cbn [map_request rename_term] in PMY;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMY).
 pose proof (ArithmeticOriginalStepProgram.exists_model G (ArithmeticPullbackBounds.limit B) U (Succ (ArithmeticPullbackBounds.limit B))) as EX.
 unfold shift_term in EX;repeat progress (cbn [map_request rename_term] in EX;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in EX).
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply (with_all _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term v) (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term K) (shift_term D) (shift_term Q) (shift_term U) (shift_term V) (shift_term L) (shift_term E) (fun i=>shift_term (h i)) (fun i=>shift_term (k i)) (shift_term Y) (Var 0)).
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
 - apply under;exact PME.
 - apply under;exact PMh.
 - apply under;exact PMk.
 - apply under;exact PBY.
 - apply under;exact PMY.
 - eapply and_right;apply here.
Defined.
Definition with_large G B R N H S X n t j u v f g K D Q U V L E h k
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
 (ME:derives G (certificate (Standard (ArithmeticPullbackBounds.limit B) L (ArithmeticPullbackBounds.limit B)) E))
 (Mh:derives G (ArithmeticCountedModelSyntax.point (ArithmeticPullbackBounds.limit B) h))
 (Mk:derives G (ArithmeticStandardExtensionModels.point (ArithmeticPullbackBounds.limit B) h k))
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
 pose proof (renaming _ _ Datatypes.S ME) as PME.
 rewrite certificate_rename in PME.
 repeat progress (cbn [map_request rename_term] in PME;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PME).
 pose proof (renaming _ _ Datatypes.S Mh) as PMh.
 rewrite ArithmeticCountedModelSyntax.point_rename in PMh.
 repeat progress (cbn [map_request rename_term] in PMh;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMh).
 pose proof (renaming _ _ Datatypes.S Mk) as PMk.
 rewrite ArithmeticStandardExtensionModels.point_rename in PMk.
 repeat progress (cbn [map_request rename_term] in PMk;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMk).
 pose proof (ArithmeticNormalStepProgram.exists_model G (ArithmeticPullbackBounds.limit B) V (Succ (ArithmeticPullbackBounds.limit B))) as EX.
 unfold shift_term in EX;repeat progress (cbn [map_request rename_term] in EX;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in EX).
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite package_rename.
 eapply (with_output _ (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term X) (shift_term n) (shift_term t) (shift_term j) (shift_term u) (shift_term v) (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term K) (shift_term D) (shift_term Q) (shift_term U) (shift_term V) (shift_term L) (shift_term E) (fun i=>shift_term (h i)) (fun i=>shift_term (k i)) (Var 0)).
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
 - apply under;exact PME.
 - apply under;exact PMh.
 - apply under;exact PMk.
 - assert (EB:rename_term Datatypes.S (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit B)))=ArithmeticFiniteSetActions.capacity (Succ (ArithmeticPullbackBounds.limit (shift_term B)))) by (unfold ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite ArithmeticPullbackBounds.limit_rename;reflexivity).
   match goal with |-derives (?A0::?G0) _=>pose proof (and_left _ _ _ (here G0 A0)) as HB end.
   match type of HB with derives ?G0 _=>exact (eq_rect _ (fun bound=>derives G0 (Le (Var 0) bound)) HB _ EB) end.
 - eapply and_right;apply here.
Defined.
Definition with_large_counted G B R N H S X n t j u v f g K D Q U V L E h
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
 (ME:derives G (certificate (Standard (ArithmeticPullbackBounds.limit B) L (ArithmeticPullbackBounds.limit B)) E))
 (Mh:derives G (ArithmeticCountedModelSyntax.point (ArithmeticPullbackBounds.limit B) h))
 : derives G (package B n t j u v).
Proof.
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ HI) as PHI;rewrite ArithmeticStandardExtensionModels.requests_length in PHI;unfold raise in PHI.
 rewrite inputs_rename in PHI.
 repeat progress (cbn [map_request rename_term] in PHI;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PHI).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ Mf) as PMf;rewrite ArithmeticStandardExtensionModels.requests_length in PMf;unfold raise in PMf.
 rewrite ArithmeticCountedModelSyntax.point_rename in PMf.
 repeat progress (cbn [map_request rename_term] in PMf;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMf).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ Mg) as PMg;rewrite ArithmeticStandardExtensionModels.requests_length in PMg;unfold raise in PMg.
 rewrite ArithmeticStandardExtensionModels.point_rename in PMg.
 repeat progress (cbn [map_request rename_term] in PMg;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMg).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ MK) as PMK;rewrite ArithmeticStandardExtensionModels.requests_length in PMK;unfold raise in PMK.
 rewrite certificate_rename in PMK.
 repeat progress (cbn [map_request rename_term] in PMK;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMK).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ MD) as PMD;rewrite ArithmeticStandardExtensionModels.requests_length in PMD;unfold raise in PMD.
 rewrite certificate_rename in PMD.
 repeat progress (cbn [map_request rename_term] in PMD;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMD).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ MQ) as PMQ;rewrite ArithmeticStandardExtensionModels.requests_length in PMQ;unfold raise in PMQ.
 rewrite ArithmeticNormalStepProgram.model_rename in PMQ.
 repeat progress (cbn [map_request rename_term] in PMQ;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMQ).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ BU) as PBU;rewrite ArithmeticStandardExtensionModels.requests_length in PBU;unfold raise in PBU.
 unfold ArithmeticFiniteSetActions.capacity in PBU;cbn [rename_formula rename_term] in PBU.
 repeat progress (cbn [map_request rename_term] in PBU;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PBU).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ MU) as PMU;rewrite ArithmeticStandardExtensionModels.requests_length in PMU;unfold raise in PMU.
 rewrite certificate_rename in PMU.
 repeat progress (cbn [map_request rename_term] in PMU;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMU).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ BV) as PBV;rewrite ArithmeticStandardExtensionModels.requests_length in PBV;unfold raise in PBV.
 unfold ArithmeticFiniteSetActions.capacity in PBV;cbn [rename_formula rename_term] in PBV.
 repeat progress (cbn [map_request rename_term] in PBV;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PBV).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ MV) as PMV;rewrite ArithmeticStandardExtensionModels.requests_length in PMV;unfold raise in PMV.
 rewrite certificate_rename in PMV.
 repeat progress (cbn [map_request rename_term] in PMV;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMV).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ ML) as PML;rewrite ArithmeticStandardExtensionModels.requests_length in PML;unfold raise in PML.
 rewrite certificate_rename in PML.
 repeat progress (cbn [map_request rename_term] in PML;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PML).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ ME) as PME;rewrite ArithmeticStandardExtensionModels.requests_length in PME;unfold raise in PME.
 rewrite certificate_rename in PME.
 repeat progress (cbn [map_request rename_term] in PME;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PME).
 pose proof (ArithmeticModelTelescope.push (ArithmeticStandardExtensionModels.requests (ArithmeticPullbackBounds.limit B) h) G _ Mh) as PMh;rewrite ArithmeticStandardExtensionModels.requests_length in PMh;unfold raise in PMh.
 rewrite ArithmeticCountedModelSyntax.point_rename in PMh.
 repeat progress (cbn [map_request rename_term] in PMh;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMh).
 apply (ArithmeticStandardExtensionModels.use_point G (ArithmeticPullbackBounds.limit B) h (package B n t j u v));unfold raise;rewrite package_rename.
 unfold up at 1;rewrite ArithmeticPullbackBounds.limit_rename.
 eapply (with_large _ (up 7 B) (up 7 R) (up 7 N) (up 7 H) (up 7 S) (up 7 X) (up 7 n) (up 7 t) (up 7 j) (up 7 u) (up 7 v) (fun i=>up 7 (f i)) (fun i=>up 7 (g i)) (up 7 K) (up 7 D) (up 7 Q) (up 7 U) (up 7 V) (up 7 L) (up 7 E) (fun i=>up 7 (h i)) (fun i=>Var (6-i))).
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
 - apply under;exact PME.
 - apply under;exact PMh.
 - apply here.
Defined.
Definition with_source G B R N H S X n t j u v f g K D Q U V L E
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
 (ME:derives G (certificate (Standard (ArithmeticPullbackBounds.limit B) L (ArithmeticPullbackBounds.limit B)) E))
 : derives G (package B n t j u v).
Proof.
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests (ArithmeticPullbackBounds.limit B)) G _ HI) as PHI;rewrite ArithmeticCountedModelSyntax.requests_length in PHI;unfold raise in PHI.
 rewrite inputs_rename in PHI.
 repeat progress (cbn [map_request rename_term] in PHI;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PHI).
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests (ArithmeticPullbackBounds.limit B)) G _ Mf) as PMf;rewrite ArithmeticCountedModelSyntax.requests_length in PMf;unfold raise in PMf.
 rewrite ArithmeticCountedModelSyntax.point_rename in PMf.
 repeat progress (cbn [map_request rename_term] in PMf;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMf).
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests (ArithmeticPullbackBounds.limit B)) G _ Mg) as PMg;rewrite ArithmeticCountedModelSyntax.requests_length in PMg;unfold raise in PMg.
 rewrite ArithmeticStandardExtensionModels.point_rename in PMg.
 repeat progress (cbn [map_request rename_term] in PMg;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMg).
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests (ArithmeticPullbackBounds.limit B)) G _ MK) as PMK;rewrite ArithmeticCountedModelSyntax.requests_length in PMK;unfold raise in PMK.
 rewrite certificate_rename in PMK.
 repeat progress (cbn [map_request rename_term] in PMK;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMK).
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests (ArithmeticPullbackBounds.limit B)) G _ MD) as PMD;rewrite ArithmeticCountedModelSyntax.requests_length in PMD;unfold raise in PMD.
 rewrite certificate_rename in PMD.
 repeat progress (cbn [map_request rename_term] in PMD;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMD).
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests (ArithmeticPullbackBounds.limit B)) G _ MQ) as PMQ;rewrite ArithmeticCountedModelSyntax.requests_length in PMQ;unfold raise in PMQ.
 rewrite ArithmeticNormalStepProgram.model_rename in PMQ.
 repeat progress (cbn [map_request rename_term] in PMQ;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMQ).
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests (ArithmeticPullbackBounds.limit B)) G _ BU) as PBU;rewrite ArithmeticCountedModelSyntax.requests_length in PBU;unfold raise in PBU.
 unfold ArithmeticFiniteSetActions.capacity in PBU;cbn [rename_formula rename_term] in PBU.
 repeat progress (cbn [map_request rename_term] in PBU;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PBU).
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests (ArithmeticPullbackBounds.limit B)) G _ MU) as PMU;rewrite ArithmeticCountedModelSyntax.requests_length in PMU;unfold raise in PMU.
 rewrite certificate_rename in PMU.
 repeat progress (cbn [map_request rename_term] in PMU;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMU).
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests (ArithmeticPullbackBounds.limit B)) G _ BV) as PBV;rewrite ArithmeticCountedModelSyntax.requests_length in PBV;unfold raise in PBV.
 unfold ArithmeticFiniteSetActions.capacity in PBV;cbn [rename_formula rename_term] in PBV.
 repeat progress (cbn [map_request rename_term] in PBV;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PBV).
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests (ArithmeticPullbackBounds.limit B)) G _ MV) as PMV;rewrite ArithmeticCountedModelSyntax.requests_length in PMV;unfold raise in PMV.
 rewrite certificate_rename in PMV.
 repeat progress (cbn [map_request rename_term] in PMV;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PMV).
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests (ArithmeticPullbackBounds.limit B)) G _ ML) as PML;rewrite ArithmeticCountedModelSyntax.requests_length in PML;unfold raise in PML.
 rewrite certificate_rename in PML.
 repeat progress (cbn [map_request rename_term] in PML;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PML).
 pose proof (ArithmeticModelTelescope.push (ArithmeticCountedModelSyntax.requests (ArithmeticPullbackBounds.limit B)) G _ ME) as PME;rewrite ArithmeticCountedModelSyntax.requests_length in PME;unfold raise in PME.
 rewrite certificate_rename in PME.
 repeat progress (cbn [map_request rename_term] in PME;rewrite ?ArithmeticPullbackBounds.limit_rename,?ArithmeticStandardProgressBounds.limit_rename in PME).
 apply (ArithmeticCountedModelBridge.use_point G (ArithmeticPullbackBounds.limit B) (package B n t j u v));unfold raise;rewrite package_rename.
 unfold up at 1;rewrite ArithmeticPullbackBounds.limit_rename.
 eapply (with_large_counted _ (up 40 B) (up 40 R) (up 40 N) (up 40 H) (up 40 S) (up 40 X) (up 40 n) (up 40 t) (up 40 j) (up 40 u) (up 40 v) (fun i=>up 40 (f i)) (fun i=>up 40 (g i)) (up 40 K) (up 40 D) (up 40 Q) (up 40 U) (up 40 V) (up 40 L) (up 40 E) (fun i=>Var (39-i))).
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
 - apply under;exact PME.
 - apply here.
Defined.

End ArithmeticConstructedPullbackModels.
