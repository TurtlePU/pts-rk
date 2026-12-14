(** Normal targets of two genuine Standard paths from the same source coincide inside EA. One shared six-model trace construction and existing readback functionality discharge the stopping case without another fuel induction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardTraceParameters ArithmeticStandardTraceLimits ArithmeticStandardTraceSyntax ArithmeticStandardTraceModelSyntax ArithmeticStandardTraceModelConstruction ArithmeticStandardTraceOutput ArithmeticReadbackFunctionality ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHeadPathProgram ArithmeticStandardProgram.
Module ArithmeticStandardNormalUnique.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters ArithmeticStandardTraceLimits.ArithmeticStandardTraceLimits ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax.
Definition one_value G P R T H J K U n t d c j u (HM:derives G (ArithmeticStandardTraceModelSyntax.point P R T H J K U)) (HF:derives G (ArithmeticNormalizedFacts.fact U (Succ (erasure_limit P)) ArithmeticNormalizedProgram.ReadN [n;t;d;c])) (HU:derives G (ArithmeticStandardTraceOutput.result P J K U n t j u)) : derives G (Eq c u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticStandardTraceModelSyntax.point_rename in PM.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticNormalizedFacts.fact_rename in PF;cbn [rename_term] in PF;rewrite erasure_limit_rename in PF.
 unfold ArithmeticStandardTraceOutput.result in HU;eapply ex_elim;[exact HU|];unfold shift_formula;cbn [rename_formula].
 eapply (ArithmeticReadbackFunctionality.readback_unique _ true (erasure_limit (rename_parameters Datatypes.S P)) (syntax_limit (rename_parameters Datatypes.S P)) (shift_term R) (shift_term U) (shift_term n) (shift_term t) (shift_term d) (Var 0) (shift_term c) (shift_term u)).
 - eapply ArithmeticStandardTraceModelSyntax.target_syntax;apply under;exact PM.
 - eapply ArithmeticStandardTraceModelSyntax.target_erasure;apply under;exact PM.
 - apply under;exact PF.
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition results G P R T H J K U n t i c j u (HM:derives G (ArithmeticStandardTraceModelSyntax.point P R T H J K U)) (HC:derives G (ArithmeticStandardTraceOutput.result P J K U n t i c)) (HU:derives G (ArithmeticStandardTraceOutput.result P J K U n t j u)) : derives G (Eq c u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticStandardTraceModelSyntax.point_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;rewrite ArithmeticStandardTraceOutput.result_rename in PHU.
 unfold ArithmeticStandardTraceOutput.result in HC;eapply ex_elim;[exact HC|];unfold shift_formula;cbn [rename_formula].
 eapply (one_value _ (rename_parameters Datatypes.S P) (shift_term R) (shift_term T) (shift_term H) (shift_term J) (shift_term K) (shift_term U) (shift_term n) (shift_term t) (Var 0) (shift_term c) (shift_term j) (shift_term u));[apply under;exact PHM|eapply and_right;eapply and_right;apply here|apply under;exact PHU].
Defined.
Definition with_models G P R T H J K U n t i c j u (HM:derives G (ArithmeticStandardTraceModelSyntax.point P R T H J K U))
 (HO:derives G (ArithmeticStandardTraceModelSyntax.original P))
 (HC:derives G (source P n t i c))
 (HU:derives G (source P n t j u))
 (NC:derives G (normal P n c))
 (NU:derives G (normal P n u))
: derives G (Eq c u).
Proof.
 exact (results G P R T H J K U n t i c j u HM (ArithmeticStandardTraceOutput.readback G P R T H J K U n t i c HO HM HC NC) (ArithmeticStandardTraceOutput.readback G P R T H J K U n t j u HO HM HU NU)).
Defined.
Definition unique G P n t i c j u
 (HO:derives G (ArithmeticStandardTraceModelSyntax.original P))
 (HC:derives G (source P n t i c))
 (HU:derives G (source P n t j u))
 (NC:derives G (normal P n c))
 (NU:derives G (normal P n u))
: derives G (Eq c u).
Proof.
 pose proof (push 6 (storage P) G _ HO) as PHO;unfold raise in PHO;rewrite ArithmeticStandardTraceModelSyntax.original_rename in PHO.
 pose proof (push 6 (storage P) G _ HC) as PHC;unfold raise in PHC;rewrite source_rename in PHC.
 pose proof (push 6 (storage P) G _ HU) as PHU;unfold raise in PHU;rewrite source_rename in PHU.
 pose proof (push 6 (storage P) G _ NC) as PNC;unfold raise in PNC;rewrite normal_rename in PNC.
 pose proof (push 6 (storage P) G _ NU) as PNU;unfold raise in PNU;rewrite normal_rename in PNU.
 pose proof (ArithmeticStandardTraceModelConstruction.construct G P) as HP.
 unfold ArithmeticStandardTraceModelSyntax.package in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;cbn [rename_formula].
 eapply (with_models _ (up_parameters 6 P) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) (up 6 n) (up 6 t) (up 6 i) (up 6 c) (up 6 j) (up 6 u));[apply here|apply under;exact PHO|apply under;exact PHC|apply under;exact PHU|apply under;exact PNC|apply under;exact PNU].
Defined.
Definition instance B R N H S:=StandardTraceParameters B B R B N B H B S Zero Zero Zero Zero Zero Zero Zero Zero Zero.
Definition same_carrier G B R N H S n t i c j u
 (MR:derives G (ArithmeticCheckerFacts.model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ B) N (Succ B)))
 (MH:derives G (ArithmeticHeadPathProgram.model B N (Succ B) H))
 (MS:derives G (ArithmeticStandardProgram.model B H (Succ B) S))
 (HC:derives G (ArithmeticStandardProgram.fact B S n t i c))
 (HU:derives G (ArithmeticStandardProgram.fact B S n t j u))
 (NC:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;c]))
 (NU:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;u])) : derives G (Eq c u).
Proof.
 eapply (unique G (instance B R N H S) n t i c j u);[|exact HC|exact HU|exact NC|exact NU].
 unfold ArithmeticStandardTraceModelSyntax.original;apply and_intro;[exact MR|apply and_intro;[exact MN|apply and_intro;[exact MH|apply and_intro;[exact MS|apply eq_reflexivity]]]].
Defined.

End ArithmeticStandardNormalUnique.
