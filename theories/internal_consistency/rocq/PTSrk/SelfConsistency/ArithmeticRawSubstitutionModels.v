(** Construct all five original/offset models and an actual original Substitute witness with a fixed elementary bound. Only original source scope, replacement scope and the cutoff guard are premises. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionBounds ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionTotality ArithmeticRawSubstitutionModelSyntax ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram ArithmeticOriginalModelExistence ArithmeticFiniteSetActions.
Module ArithmeticRawSubstitutionModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax ArithmeticRawSubstitutionModelSyntax.ArithmeticRawSubstitutionModelSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition ready G B S n v R T U Q D
 (HM:derives G (model B S (Succ B))) (HV:derives G (fact S (Succ B) Scope [n;v])) (MR:derives G (model (offsets B) R (Succ (offsets B)))) (MT:derives G (ArithmeticOffsetShiftProgram.model (offsets B) R (Succ (offsets B)) T (Succ (offsets B)))) (MU:derives G (model (shifts B) U (Succ (shifts B)))) (MQ:derives G (model (scopes B) Q (Succ (scopes B)))) (MD:derives G (model (target B) D (Succ (target B)))) : derives G (conditions (instance B S n v R T U Q D)).
Proof.
 unfold conditions;apply and_intro;[exact HM|].
 apply and_intro;[|].
 - unfold ArithmeticOffsetShiftCoherenceSetup.conditions;apply and_intro;[exact MR|apply and_intro;[exact MT|apply and_intro;[exact MU|apply reflexive]]].
 - apply and_intro;[apply reflexive|apply and_intro;[exact MQ|]].
   apply and_intro;[apply extend_right|apply and_intro;[apply extend_left|apply and_intro;[exact MD|]]].
   apply and_intro;[apply extend_right|apply and_intro;[apply extend_left|apply and_intro;[exact HV|apply eq_reflexivity]]]. Defined.
Definition from_tables G B S n v k t R T U Q D
 (HM:derives G (model B S (Succ B))) (HK:derives G (Le k n)) (HS:derives G (fact S (Succ B) Scope [Succ n;t])) (HV:derives G (fact S (Succ B) Scope [n;v])) (MR:derives G (model (offsets B) R (Succ (offsets B)))) (MT:derives G (ArithmeticOffsetShiftProgram.model (offsets B) R (Succ (offsets B)) T (Succ (offsets B)))) (MU:derives G (model (shifts B) U (Succ (shifts B)))) (MQ:derives G (model (scopes B) Q (Succ (scopes B)))) (MD:derives G (model (target B) D (Succ (target B)))) (BR:derives G (Le R (capacity (Succ (offsets B))))) (BT:derives G (Le T (capacity (Succ (offsets B))))) (BU:derives G (Le U (capacity (Succ (shifts B))))) (BQ:derives G (Le Q (capacity (Succ (scopes B))))) (BD:derives G (Le D (capacity (Succ (target B))))) : derives G (package B S n v k t).
Proof.
 eapply introduce;[exact BR|exact BT|exact BU|exact BQ|exact BD|].
 unfold point;apply and_intro;[exact MR|apply and_intro;[exact MT|apply and_intro;[exact MU|apply and_intro;[exact MQ|apply and_intro;[exact MD|]]]]].
 exact (ArithmeticRawSubstitutionTotality.substitute_total G (instance B S n v R T U Q D) k t (ready G B S n v R T U Q D HM HV MR MT MU MQ MD) HK HS). Defined.
Definition after_scope G B S n v k t R T U Q
 (HM:derives G (model B S (Succ B))) (HK:derives G (Le k n)) (HS:derives G (fact S (Succ B) Scope [Succ n;t])) (HV:derives G (fact S (Succ B) Scope [n;v])) (MR:derives G (model (offsets B) R (Succ (offsets B)))) (MT:derives G (ArithmeticOffsetShiftProgram.model (offsets B) R (Succ (offsets B)) T (Succ (offsets B)))) (MU:derives G (model (shifts B) U (Succ (shifts B)))) (MQ:derives G (model (scopes B) Q (Succ (scopes B)))) (BR:derives G (Le R (capacity (Succ (offsets B))))) (BT:derives G (Le T (capacity (Succ (offsets B))))) (BU:derives G (Le U (capacity (Succ (shifts B))))) (BQ:derives G (Le Q (capacity (Succ (scopes B))))) : derives G (package B S n v k t).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite model_rename in PHM;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [map] in PHS;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite fact_rename in PHV;cbn [map] in PHV;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHV.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticOffsetShiftProgram.model_rename in PMT;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite model_rename in PMU;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PMU.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite model_rename in PMQ;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PMQ.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;unfold capacity in PBR;cbn [rename_formula rename_term] in PBR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;unfold capacity in PBT;cbn [rename_formula rename_term] in PBT;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PBT.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;unfold capacity in PBU;cbn [rename_formula rename_term] in PBU;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PBU.
 pose proof (renaming _ _ Datatypes.S BQ) as PBQ;unfold capacity in PBQ;cbn [rename_formula rename_term] in PBQ;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PBQ.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (target B) (Succ (target B))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite !target_rename in V.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply from_tables;[relax PHM|relax PHK|relax PHS|relax PHV|relax PMR|relax PMT|relax PMU|relax PMQ|eapply and_right;apply here|relax PBR|relax PBT|relax PBU|relax PBQ|eapply and_left;apply here]. Defined.
Definition after_shift G B S n v k t R T U
 (HM:derives G (model B S (Succ B))) (HK:derives G (Le k n)) (HS:derives G (fact S (Succ B) Scope [Succ n;t])) (HV:derives G (fact S (Succ B) Scope [n;v])) (MR:derives G (model (offsets B) R (Succ (offsets B)))) (MT:derives G (ArithmeticOffsetShiftProgram.model (offsets B) R (Succ (offsets B)) T (Succ (offsets B)))) (MU:derives G (model (shifts B) U (Succ (shifts B)))) (BR:derives G (Le R (capacity (Succ (offsets B))))) (BT:derives G (Le T (capacity (Succ (offsets B))))) (BU:derives G (Le U (capacity (Succ (shifts B))))) : derives G (package B S n v k t).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite model_rename in PHM;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [map] in PHS;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite fact_rename in PHV;cbn [map] in PHV;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHV.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticOffsetShiftProgram.model_rename in PMT;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite model_rename in PMU;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;unfold capacity in PBR;cbn [rename_formula rename_term] in PBR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;unfold capacity in PBT;cbn [rename_formula rename_term] in PBT;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PBT.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;unfold capacity in PBU;cbn [rename_formula rename_term] in PBU;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PBU.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (scopes B) (Succ (scopes B))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite !scopes_rename in V.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply after_scope;[relax PHM|relax PHK|relax PHS|relax PHV|relax PMR|relax PMT|relax PMU|eapply and_right;apply here|relax PBR|relax PBT|relax PBU|eapply and_left;apply here]. Defined.
Definition after_offset G B S n v k t R T
 (HM:derives G (model B S (Succ B))) (HK:derives G (Le k n)) (HS:derives G (fact S (Succ B) Scope [Succ n;t])) (HV:derives G (fact S (Succ B) Scope [n;v])) (MR:derives G (model (offsets B) R (Succ (offsets B)))) (MT:derives G (ArithmeticOffsetShiftProgram.model (offsets B) R (Succ (offsets B)) T (Succ (offsets B)))) (BR:derives G (Le R (capacity (Succ (offsets B))))) (BT:derives G (Le T (capacity (Succ (offsets B))))) : derives G (package B S n v k t).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite model_rename in PHM;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [map] in PHS;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite fact_rename in PHV;cbn [map] in PHV;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHV.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticOffsetShiftProgram.model_rename in PMT;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PMT.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;unfold capacity in PBR;cbn [rename_formula rename_term] in PBR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;unfold capacity in PBT;cbn [rename_formula rename_term] in PBT;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PBT.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (shifts B) (Succ (shifts B))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite !shifts_rename in V.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply after_shift;[relax PHM|relax PHK|relax PHS|relax PHV|relax PMR|relax PMT|eapply and_right;apply here|relax PBR|relax PBT|eapply and_left;apply here]. Defined.
Definition after_original G B S n v k t R
 (HM:derives G (model B S (Succ B))) (HK:derives G (Le k n)) (HS:derives G (fact S (Succ B) Scope [Succ n;t])) (HV:derives G (fact S (Succ B) Scope [n;v])) (MR:derives G (model (offsets B) R (Succ (offsets B)))) (BR:derives G (Le R (capacity (Succ (offsets B))))) : derives G (package B S n v k t).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite model_rename in PHM;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [map] in PHS;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite fact_rename in PHV;cbn [map] in PHV;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHV.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;unfold capacity in PBR;cbn [rename_formula rename_term] in PBR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PBR.
 pose proof (ArithmeticOffsetShiftProgram.exists_model G (offsets B) R (Succ (offsets B)) (Succ (offsets B))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite !offsets_rename in V.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply after_offset;[relax PHM|relax PHK|relax PHS|relax PHV|relax PMR|eapply and_right;apply here|relax PBR|eapply and_left;apply here]. Defined.
Definition construct G B S n v k t
 (HM:derives G (model B S (Succ B))) (HK:derives G (Le k n)) (HS:derives G (fact S (Succ B) Scope [Succ n;t])) (HV:derives G (fact S (Succ B) Scope [n;v])) : derives G (package B S n v k t).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite model_rename in PHM;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [map] in PHS;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite fact_rename in PHV;cbn [map] in PHV;rewrite ?offsets_rename,?shifts_rename,?scopes_rename,?target_rename in PHV.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (offsets B) (Succ (offsets B))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite !offsets_rename in V.
 eapply ex_elim;[exact V|].
 unfold shift_formula;rewrite package_rename.
 eapply after_original;[relax PHM|relax PHK|relax PHS|relax PHV|eapply and_right;apply here|eapply and_left;apply here]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 6
 (Imp (model (Var 5) (Var 4) (Succ (Var 5)))
 (Imp (Le (Var 1) (Var 3))
 (Imp (fact (Var 4) (Succ (Var 5)) Scope [Succ (Var 3);Var 0])
 (Imp (fact (Var 4) (Succ (Var 5)) Scope [Var 3;Var 2])
 (package (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 6 apply all_intro;do 4 apply imp_intro;eapply construct;[apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.

End ArithmeticRawSubstitutionModels.
