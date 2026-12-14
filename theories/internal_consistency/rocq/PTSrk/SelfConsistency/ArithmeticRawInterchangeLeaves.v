(** Substitution interchange at sorts and all three variable cases. Non-selected variables reuse alignment and original Shift cancellation; the selected case reuses lookup and replacement functionality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticRawReplacementProgram ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup ArithmeticRawReplacementFunctionLeaves ArithmeticRawReplacementFunctionality ArithmeticOperationLeaves ArithmeticAlignedLookupAgreement ArithmeticIndexBump ArithmeticShiftCancellation ArithmeticEnvironmentLookupFunctionality ArithmeticSubstitutionVariableValues.
Module ArithmeticRawInterchangeLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations.
Definition sort G P n E F d w a x h y (HM:derives G (conditions P))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;unary TSort a;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ n;F;unary TSort a;h]))
 (HO:derives G (target P Substitute [d;w;h;y])) : derives G (Eq y x).
Proof.
 pose proof (ArithmeticRawReplacementFunctionLeaves.sort_value G _ _ _ _ n E a x (raw_model G P HM) HL) as EX.
 pose proof (ArithmeticRawReplacementFunctionLeaves.sort_value G _ _ _ _ (Succ n) F a h (raw_model G P HM) HJ) as EH.
 eapply transitivity;[|exact EX].
 eapply ArithmeticOperationLeaves.substitution_sort_value;[exact (completion_model G P HM)|].
 eapply transport;[|exact HO];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact EH|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition renamed G P n E F d w a i b j x h y (HM:derives G (conditions P))
 (HD:derives G (Le d (bound P))) (HA:derives G (aligned P d E F))
 (HN:derives G (target P Natural [a;i])) (HB:derives G (target P Natural [b;j]))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;unary TVar b;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ n;F;unary TVar a;h]))
 (HO:derives G (target P Substitute [d;w;h;y]))
 (HI:derives G (ArithmeticIndexBump.bump d j i)) : derives G (Eq y x).
Proof.
 pose proof (variable_lookup G P n E b j x HM HB HL) as LE.
 pose proof (variable_lookup G P (Succ n) F a i h HM HN HJ) as LF.
 pose proof (ArithmeticAlignedLookupAgreement.lookup_naturality G (ArithmeticHereditaryNaturalitySetup.base (naturality P)) (lookup_bound P) (lookup_table P)
 d d E F j i x h (ArithmeticHereditaryNaturalitySetup.alignment_conditions G _ (naturality_conditions G P HM))
 (ArithmeticHereditaryNaturalitySetup.lookup_model G _ (naturality_conditions G P HM))
 (ArithmeticHereditaryNaturalitySetup.lookup_capacity G _ (naturality_conditions G P HM)) HD HA LE LF HI) as HS.
 exact (ArithmeticShiftCancellation.cancel G _ _ d w x h y (completion_model G P HM) HS HO).
Defined.
Definition below G P n E F d w a i x h y (HM:derives G (conditions P))
 (HD:derives G (Le d (bound P))) (HA:derives G (aligned P d E F))
 (HN:derives G (input P Natural [a;i])) (HI:derives G (Le (Succ i) d))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;unary TVar a;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ n;F;unary TVar a;h]))
 (HO:derives G (target P Substitute [d;w;h;y])) : derives G (Eq y x).
Proof.
 pose proof (input_target G P Natural [a;i] HM HN) as NN.
 eapply renamed;[exact HM|exact HD|exact HA|exact NN|exact NN|exact HL|exact HJ|exact HO|].
 apply or_left,and_intro;[exact HI|apply eq_reflexivity].
Defined.
Definition above G P n E F d w a i b x h y (HM:derives G (conditions P))
 (HD:derives G (Le d (bound P))) (HA:derives G (aligned P d E F))
 (HN:derives G (input P Natural [a;Succ i])) (HB:derives G (input P Natural [b;i])) (HI:derives G (Le d i))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;unary TVar b;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ n;F;unary TVar a;h]))
 (HO:derives G (target P Substitute [d;w;h;y])) : derives G (Eq y x).
Proof.
 eapply renamed;[exact HM|exact HD|exact HA|exact (input_target G P Natural [a;Succ i] HM HN)|exact (input_target G P Natural [b;i] HM HB)|exact HL|exact HJ|exact HO|].
 apply or_right,and_intro;[exact HI|apply eq_reflexivity].
Defined.
Definition selected_value G P d F w h y b (HM:derives G (conditions P))
 (HN:derives G (target P Natural [b;d]))
 (HG:derives G (old P ArithmeticHereditaryProgram.EnvGet [F;d;unary TVar b]))
 (HH:derives G (old P ArithmeticHereditaryProgram.EnvGet [F;d;h]))
 (HO:derives G (target P Substitute [d;w;h;y])) : derives G (Eq y w).
Proof.
 pose proof (ArithmeticEnvironmentLookupFunctionality.lookup_unique G _ _ _ _ F d h (unary TVar b) (worker_model G P HM) HH HG) as EH.
 eapply ArithmeticSubstitutionVariableValues.selected_value;[exact (completion_model G P HM)|exact HN|].
 eapply transport;[|exact HO];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EH|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition selected_case G P n E F d u w a x h y (HM:derives G (conditions P))
 (HN:derives G (input P Natural [a;d])) (HV:derives G (selected P d F))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;u;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ n;F;unary TVar a;h]))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;u;w]))
 (HO:derives G (target P Substitute [d;w;h;y])) : derives G (Eq y x).
Proof.
 pose proof (ArithmeticRawReplacementFunctionality.replacement_unique G _ _ _ _ n E u w x (syntax_model G P HM) (raw_model G P HM) HW HL) as EQ.
 pose proof (variable_lookup G P (Succ n) F a d h HM (input_target G P Natural [a;d] HM HN) HJ) as HG.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HG) as PG;rewrite old_rename in PG;cbn [map] in PG.
 pose proof (renaming _ _ Datatypes.S HO) as PO;rewrite target_rename in PO;cbn [map] in PO.
 pose proof (renaming _ _ Datatypes.S EQ) as PE;cbn [rename_formula] in PE.
 eapply ex_elim;[exact HV|].
 unfold shift_formula;cbn [rename_formula].
 eapply transitivity;[|relax PE].
 eapply selected_value;[relax PM|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|relax PG|relax PO].
Defined.

End ArithmeticRawInterchangeLeaves.
