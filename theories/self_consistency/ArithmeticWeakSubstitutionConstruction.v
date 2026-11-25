(** EA constructs every target table and the literal weak reduction after original single substitution. The universal theorem has only source models/facts and the cutoff guard as premises. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakSubstitutionSetup ArithmeticWeakSubstitution ArithmeticWeakSubstitutionModelSyntax ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeModels ArithmeticSubstitutionInterchangeModelSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedModelExistence ArithmeticFiniteSetActions.
Module ArithmeticWeakSubstitutionConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakSubstitutionSetup.ArithmeticWeakSubstitutionSetup ArithmeticWeakSubstitutionModelSyntax.ArithmeticWeakSubstitutionModelSyntax.
Definition with_auxiliary G C R N n k v t d u a b S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2 T (MR:derives G (model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model C R (Succ C) N (Succ C)))
 (HK:derives G (Le k n))
 (HV:derives G (fact R (Succ C) Scope [n;v]))
 (HS:derives G (fact N (Succ C) (slot WeakTarget) [Succ n;t;d;u]))
 (HI:derives G (fact R (Succ C) Substitute [k;v;t;a]))
 (HO:derives G (fact R (Succ C) Substitute [k;v;u;b]))
 (BD:derives G (Le D1 (ArithmeticSubstitutionInterchangeModelSyntax.storage C)))
 (HP:derives G (ArithmeticSubstitutionInterchangeModelSyntax.point C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2))
 (BT:derives G (Le T (ArithmeticFiniteSetActions.capacity (Succ (auxiliary_limit C)))))
 (MT:derives G (ArithmeticNormalizedFacts.model (auxiliary_limit C) D1 (Succ (original_limit C)) T (Succ (auxiliary_limit C)))) : derives G (result C n a d b).
Proof.
 pose proof (ArithmeticSubstitutionInterchangeModels.ready G C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2 MR HP) as HM.
 assert (HW:derives G (conditions (WeakSubstitutionParameters (ArithmeticSubstitutionInterchangeModelSyntax.instance C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2) N (auxiliary_limit C) T))).
 { apply and_intro;[exact HM|apply and_intro;[exact MN|apply and_intro;[exact MT|apply ArithmeticOrderDeductions.reflexive]]]. }
 eapply introduce;[exact BD|exact BT|exact (ArithmeticSubstitutionInterchangeSetup.output_model G (ArithmeticSubstitutionInterchangeModelSyntax.instance C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2) HM)|exact MT|].
 exact (ArithmeticWeakSubstitution.substitute_transport G (WeakSubstitutionParameters (ArithmeticSubstitutionInterchangeModelSyntax.instance C R S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2) N (auxiliary_limit C) T) n k v t d u a b HW HK HV HS HI HO). Defined.
Definition from_tables G C R N n k v t d u a b S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2 (MR:derives G (model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model C R (Succ C) N (Succ C)))
 (HK:derives G (Le k n))
 (HV:derives G (fact R (Succ C) Scope [n;v]))
 (HS:derives G (fact N (Succ C) (slot WeakTarget) [Succ n;t;d;u]))
 (HI:derives G (fact R (Succ C) Substitute [k;v;t;a]))
 (HO:derives G (fact R (Succ C) Substitute [k;v;u;b]))
 (BD:derives G (Le D1 (ArithmeticSubstitutionInterchangeModelSyntax.storage C)))
 (HP:derives G (ArithmeticSubstitutionInterchangeModelSyntax.point C S0 R0 T0 U0 Q0 D0 S1 R1 T1 U1 Q1 D1 T2)) : derives G (result C n a d b).
Proof.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (auxiliary_limit C) D1 (Succ (original_limit C)) (Succ (auxiliary_limit C))) as V.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;cbn [rename_term map] in PMR.
 pose proof (renaming _ _ Datatypes.S MN) as PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;cbn [rename_term map] in PMN.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_term map] in PHK.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite fact_rename in PHV;cbn [rename_term map] in PHV.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite fact_rename in PHI;cbn [rename_term map] in PHI.
 pose proof (renaming _ _ Datatypes.S HO) as PHO;rewrite fact_rename in PHO;cbn [rename_term map] in PHO.
 pose proof (renaming _ _ Datatypes.S BD) as PBD;cbn [rename_formula] in PBD;rewrite ArithmeticSubstitutionInterchangeModelSyntax.storage_rename in PBD;cbn [rename_term map] in PBD.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite ArithmeticSubstitutionInterchangeModelSyntax.point_rename in PHP;cbn [rename_term map] in PHP.
 unfold BEx,shift_term in V;cbn [rename_term] in V;rewrite !auxiliary_limit_rename,!original_limit_rename in V.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite result_rename.
 eapply (with_auxiliary _ (shift_term C) (shift_term R) (shift_term N) (shift_term n) (shift_term k) (shift_term v) (shift_term t) (shift_term d) (shift_term u) (shift_term a) (shift_term b) (shift_term S0) (shift_term R0) (shift_term T0) (shift_term U0) (shift_term Q0) (shift_term D0) (shift_term S1) (shift_term R1) (shift_term T1) (shift_term U1) (shift_term Q1) (shift_term D1) (shift_term T2) (Var 0));
 [apply under;exact PMR|apply under;exact PMN|apply under;exact PHK|apply under;exact PHV|apply under;exact PHS|apply under;exact PHI|apply under;exact PHO|apply under;exact PBD|apply under;exact PHP|eapply and_left;apply here|eapply and_right;apply here]. Defined.
Definition construct G C R N n k v t d u a b (MR:derives G (model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model C R (Succ C) N (Succ C)))
 (HK:derives G (Le k n))
 (HV:derives G (fact R (Succ C) Scope [n;v]))
 (HS:derives G (fact N (Succ C) (slot WeakTarget) [Succ n;t;d;u]))
 (HI:derives G (fact R (Succ C) Substitute [k;v;t;a]))
 (HO:derives G (fact R (Succ C) Substitute [k;v;u;b])) : derives G (result C n a d b).
Proof.
 pose proof (ArithmeticSubstitutionInterchangeModels.construct G C) as Hmodels.
 pose proof (push 13 (ArithmeticSubstitutionInterchangeModelSyntax.storage C) G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;cbn [rename_term map] in PMR.
 pose proof (push 13 (ArithmeticSubstitutionInterchangeModelSyntax.storage C) G _ MN) as PMN;unfold raise in PMN;rewrite ArithmeticNormalizedFacts.model_rename in PMN;cbn [rename_term map] in PMN.
 pose proof (push 13 (ArithmeticSubstitutionInterchangeModelSyntax.storage C) G _ HK) as PHK;unfold raise in PHK;cbn [rename_term map] in PHK.
 pose proof (push 13 (ArithmeticSubstitutionInterchangeModelSyntax.storage C) G _ HV) as PHV;unfold raise in PHV;rewrite fact_rename in PHV;cbn [rename_term map] in PHV.
 pose proof (push 13 (ArithmeticSubstitutionInterchangeModelSyntax.storage C) G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (push 13 (ArithmeticSubstitutionInterchangeModelSyntax.storage C) G _ HI) as PHI;unfold raise in PHI;rewrite fact_rename in PHI;cbn [rename_term map] in PHI.
 pose proof (push 13 (ArithmeticSubstitutionInterchangeModelSyntax.storage C) G _ HO) as PHO;unfold raise in PHO;rewrite fact_rename in PHO;cbn [rename_term map] in PHO.
 pose proof (ArithmeticClauseAssignments.variable_bound 13 (ArithmeticSubstitutionInterchangeModelSyntax.storage C) G 1 ltac:(lia)) as BD;unfold up in BD;rewrite ArithmeticSubstitutionInterchangeModelSyntax.storage_rename in BD.
 unfold ArithmeticSubstitutionInterchangeModelSyntax.package in Hmodels;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact Hmodels].
 unfold raise;rewrite result_rename.
 eapply (from_tables _ (up 13 C) (up 13 R) (up 13 N) (up 13 n) (up 13 k) (up 13 v) (up 13 t) (up 13 d) (up 13 u) (up 13 a) (up 13 b) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under;exact PMR|apply under;exact PMN|apply under;exact PHK|apply under;exact PHV|apply under;exact PHS|apply under;exact PHI|apply under;exact PHO|apply under;exact BD|apply here]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 11 (Imp (model (Var 10) (Var 9) (Succ (Var 10))) (Imp (ArithmeticNormalizedFacts.model (Var 10) (Var 9) (Succ (Var 10)) (Var 8) (Succ (Var 10))) (Imp (Le (Var 6) (Var 7)) (Imp (fact (Var 9) (Succ (Var 10)) Scope [(Var 7);(Var 5)]) (Imp (fact (Var 8) (Succ (Var 10)) (slot WeakTarget) [Succ (Var 7);(Var 4);(Var 3);(Var 2)]) (Imp (fact (Var 9) (Succ (Var 10)) Substitute [(Var 6);(Var 5);(Var 4);(Var 1)]) (Imp (fact (Var 9) (Succ (Var 10)) Substitute [(Var 6);(Var 5);(Var 2);(Var 0)]) (result (Var 10) (Var 7) (Var 1) (Var 3) (Var 0))))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 11 apply all_intro;do 7 apply imp_intro;eapply construct;[apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticWeakSubstitutionConstruction.
