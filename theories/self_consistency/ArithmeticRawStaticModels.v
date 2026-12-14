(** Construct all five raw-substitution auxiliary models inside EA, independently of terms or source scopes. The ready lemma derives the literal static setup from a source model and the explicit elementary target capacity. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionStatic ArithmeticRawSubstitutionModelSyntax ArithmeticRawStaticModelSyntax ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticOriginalModelExistence ArithmeticFiniteSetActions.
Module ArithmeticRawStaticModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionModelSyntax.ArithmeticRawSubstitutionModelSyntax ArithmeticRawStaticModelSyntax.ArithmeticRawStaticModelSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Definition ready G B S W R T U Q D (HM:derives G (model B S (Succ B))) (HC:derives G (Le (target B) W))
 (HP:derives G (point B W R T U Q D)) : derives G (ArithmeticRawSubstitutionStatic.static (instance B S W R T U Q D)).
Proof.
 pose proof (and_left _ _ _ HP) as MR.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as MT.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as MU.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP)))) as MQ.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP)))) as MD.
 unfold ArithmeticRawSubstitutionStatic.static;apply and_intro;[exact HM|].
 apply and_intro;[|].
 - unfold ArithmeticOffsetShiftCoherenceSetup.conditions;apply and_intro;[exact MR|apply and_intro;[exact MT|apply and_intro;[exact MU|apply reflexive]]].
 - apply and_intro;[apply reflexive|apply and_intro;[exact MQ|]].
   apply and_intro;[apply extend_right|apply and_intro;[apply extend_left|apply and_intro;[exact MD|]]].
   apply and_intro;[eapply transitive;[apply extend_right|exact HC]|].
   apply and_intro;[eapply transitive;[apply extend_left|exact HC]|apply eq_reflexivity]. Defined.
Definition from_tables G B W R T U Q D (MR:derives G (model (offsets B) R (Succ (offsets B))))
 (MT:derives G (ArithmeticOffsetShiftProgram.model (offsets B) R (Succ (offsets B)) T (Succ (offsets B))))
 (MU:derives G (model (shifts B) U (Succ (shifts B))))
 (MQ:derives G (model (scopes B) Q (Succ (scopes B))))
 (MD:derives G (model W D (Succ W)))
 (BR:derives G (Le R (capacity (Succ (offsets B)))) )
 (BT:derives G (Le T (capacity (Succ (offsets B)))) )
 (BU:derives G (Le U (capacity (Succ (shifts B)))) )
 (BQ:derives G (Le Q (capacity (Succ (scopes B)))) )
 (BD:derives G (Le D (capacity (Succ (W)))) ) : derives G (package B W).
Proof. eapply introduce;[exact BR|exact BT|exact BU|exact BQ|exact BD|].
 unfold point;apply and_intro;[exact MR|apply and_intro;[exact MT|apply and_intro;[exact MU|apply and_intro;assumption]]]. Defined.
Definition after_scope G B W R T U Q (MR:derives G (model (offsets B) R (Succ (offsets B))))
 (MT:derives G (ArithmeticOffsetShiftProgram.model (offsets B) R (Succ (offsets B)) T (Succ (offsets B))))
 (MU:derives G (model (shifts B) U (Succ (shifts B))))
 (MQ:derives G (model (scopes B) Q (Succ (scopes B))))
 (BR:derives G (Le R (capacity (Succ (offsets B)))) )
 (BT:derives G (Le T (capacity (Succ (offsets B)))) )
 (BU:derives G (Le U (capacity (Succ (shifts B)))) )
 (BQ:derives G (Le Q (capacity (Succ (scopes B)))) ) : derives G (package B W).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;unfold capacity in PBR;cbn [rename_formula rename_term] in PBR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PBR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticOffsetShiftProgram.model_rename in PMT;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PMT.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;unfold capacity in PBT;cbn [rename_formula rename_term] in PBT;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PBT.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite model_rename in PMU;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;unfold capacity in PBU;cbn [rename_formula rename_term] in PBU;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PBU.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite model_rename in PMQ;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PMQ.
 pose proof (renaming _ _ Datatypes.S BQ) as PBQ;unfold capacity in PBQ;cbn [rename_formula rename_term] in PBQ;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PBQ.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (W) (Succ (W))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in V.
 eapply ex_elim;[exact V|]. unfold shift_formula;rewrite package_rename.
 eapply from_tables;[relax PMR|relax PMT|relax PMU|relax PMQ|eapply and_right;apply here|relax PBR|relax PBT|relax PBU|relax PBQ|eapply and_left;apply here]. Defined.
Definition after_shift G B W R T U (MR:derives G (model (offsets B) R (Succ (offsets B))))
 (MT:derives G (ArithmeticOffsetShiftProgram.model (offsets B) R (Succ (offsets B)) T (Succ (offsets B))))
 (MU:derives G (model (shifts B) U (Succ (shifts B))))
 (BR:derives G (Le R (capacity (Succ (offsets B)))) )
 (BT:derives G (Le T (capacity (Succ (offsets B)))) )
 (BU:derives G (Le U (capacity (Succ (shifts B)))) ) : derives G (package B W).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;unfold capacity in PBR;cbn [rename_formula rename_term] in PBR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PBR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticOffsetShiftProgram.model_rename in PMT;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PMT.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;unfold capacity in PBT;cbn [rename_formula rename_term] in PBT;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PBT.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite model_rename in PMU;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;unfold capacity in PBU;cbn [rename_formula rename_term] in PBU;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PBU.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (scopes B) (Succ (scopes B))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in V.
 eapply ex_elim;[exact V|]. unfold shift_formula;rewrite package_rename.
 eapply after_scope;[relax PMR|relax PMT|relax PMU|eapply and_right;apply here|relax PBR|relax PBT|relax PBU|eapply and_left;apply here]. Defined.
Definition after_offset G B W R T (MR:derives G (model (offsets B) R (Succ (offsets B))))
 (MT:derives G (ArithmeticOffsetShiftProgram.model (offsets B) R (Succ (offsets B)) T (Succ (offsets B))))
 (BR:derives G (Le R (capacity (Succ (offsets B)))) )
 (BT:derives G (Le T (capacity (Succ (offsets B)))) ) : derives G (package B W).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;unfold capacity in PBR;cbn [rename_formula rename_term] in PBR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PBR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticOffsetShiftProgram.model_rename in PMT;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PMT.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;unfold capacity in PBT;cbn [rename_formula rename_term] in PBT;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PBT.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (shifts B) (Succ (shifts B))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in V.
 eapply ex_elim;[exact V|]. unfold shift_formula;rewrite package_rename.
 eapply after_shift;[relax PMR|relax PMT|eapply and_right;apply here|relax PBR|relax PBT|eapply and_left;apply here]. Defined.
Definition after_original G B W R (MR:derives G (model (offsets B) R (Succ (offsets B))))
 (BR:derives G (Le R (capacity (Succ (offsets B)))) ) : derives G (package B W).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;unfold capacity in PBR;cbn [rename_formula rename_term] in PBR;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in PBR.
 pose proof (ArithmeticOffsetShiftProgram.exists_model G (offsets B) R (Succ (offsets B)) (Succ (offsets B))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in V.
 eapply ex_elim;[exact V|]. unfold shift_formula;rewrite package_rename.
 eapply after_offset;[relax PMR|eapply and_right;apply here|relax PBR|eapply and_left;apply here]. Defined.
Definition construct G B W  : derives G (package B W).
Proof.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (offsets B) (Succ (offsets B))) as V.
 unfold BEx,shift_term,capacity in V;cbn [rename_term] in V;rewrite ?offsets_rename,?shifts_rename,?scopes_rename in V.
 eapply ex_elim;[exact V|]. unfold shift_formula;rewrite package_rename.
 eapply after_original;[eapply and_right;apply here|eapply and_left;apply here]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 2 (package (Var 1) (Var 0)).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 2 apply all_intro;apply construct. Defined.

End ArithmeticRawStaticModels.
