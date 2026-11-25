(** Internally construct all three auxiliary models at the declared bounds.
    This is closure construction; lookup success is supplied by the proved
    context induction, never by an assumed completeness property. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftEnvelopes ArithmeticSerializationBounds ArithmeticFiniteSetActions ArithmeticOriginalModelExistence ArithmeticOffsetShiftProgram ArithmeticContextLookupModelSyntax.
Module ArithmeticContextLookupModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Import ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticContextLookupModelSyntax.ArithmeticContextLookupModelSyntax.

Lemma successor_rename f t : rename_term f (Succ t)=Succ (rename_term f t).
Proof. reflexivity. Qed.
Lemma capacity_rename f t : rename_term f (capacity t)=capacity (rename_term f t).
Proof. reflexivity. Qed.
Ltac normalize_bound H:=unfold shift_term in H;
 rewrite ?capacity_rename,?successor_rename,?offset_limit_rename,?completion_limit_rename in H.
Definition after_offset G B S T
 (MS:derives G (model (offset_limit B) S (Succ (offset_limit B))))
 (BS:derives G (Le S (capacity (Succ (offset_limit B)))))
 (MT:derives G (ArithmeticOffsetShiftProgram.model (offset_limit B) S (Succ (offset_limit B)) T (Succ (offset_limit B))))
 (BT:derives G (Le T (capacity (Succ (offset_limit B)))))
: derives G (package B).
Proof.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite model_rename in PMS;cbn [capacity rename_formula rename_term] in PMS;rewrite ?offset_limit_rename,?completion_limit_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [capacity rename_formula rename_term] in PBS;rewrite ?offset_limit_rename,?completion_limit_rename in PBS.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticOffsetShiftProgram.model_rename in PMT;cbn [capacity rename_formula rename_term] in PMT;rewrite ?offset_limit_rename,?completion_limit_rename in PMT.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [capacity rename_formula rename_term] in PBT;rewrite ?offset_limit_rename,?completion_limit_rename in PBT.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (completion_limit B) (Succ (completion_limit B))) as EX.
 unfold BEx in EX;normalize_bound EX;eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply introduce;[relax PBS|relax PBT|eapply and_left;apply here|].
 apply and_intro;[relax PMS|apply and_intro;[relax PMT|eapply and_right;apply here]].
Defined.
Definition after_original G B S
 (MS:derives G (model (offset_limit B) S (Succ (offset_limit B))))
 (BS:derives G (Le S (capacity (Succ (offset_limit B)))))
: derives G (package B).
Proof.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite model_rename in PMS;cbn [capacity rename_formula rename_term] in PMS;rewrite ?offset_limit_rename,?completion_limit_rename in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [capacity rename_formula rename_term] in PBS;rewrite ?offset_limit_rename,?completion_limit_rename in PBS.
 pose proof (ArithmeticOffsetShiftProgram.exists_model G (offset_limit B) S (Succ (offset_limit B)) (Succ (offset_limit B))) as EX.
 unfold BEx in EX;normalize_bound EX;eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_offset;[relax PMS|relax PBS|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition construct G B : derives G (package B).
Proof.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (offset_limit B) (Succ (offset_limit B))) as EX.
 unfold BEx in EX;normalize_bound EX;eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_original;[eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition universal : derives [] (All (package (Var 0))).
Proof. apply all_intro,construct. Defined.
End ArithmeticContextLookupModels.
Print Assumptions ArithmeticContextLookupModels.construct.
Print Assumptions ArithmeticContextLookupModels.universal.
