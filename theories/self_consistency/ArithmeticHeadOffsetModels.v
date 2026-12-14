(** Construct the target counted-head model and exact-count offset transport. Supporting original/weak models, source scope and endpoint offset facts remain explicit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadOffsetSetup ArithmeticHeadOffsetOperations ArithmeticHeadOffsetSyntax ArithmeticHeadOffsetBounds ArithmeticHeadOffset ArithmeticHeadPathProgram ArithmeticFiniteSetActions.
Module ArithmeticHeadOffsetModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticHeadOffsetSetup.ArithmeticHeadOffsetSetup ArithmeticHeadOffsetOperations.ArithmeticHeadOffsetOperations ArithmeticHeadOffsetSyntax.ArithmeticHeadOffsetSyntax ArithmeticHeadOffsetBounds.ArithmeticHeadOffsetBounds.
Definition point P V n a j b K:=And (ArithmeticHeadPathProgram.model (limit P V) (out_aux P) (Succ (out_aux_bound P)) K)
 (ArithmeticHeadPathProgram.fact (limit P V) K n a j b).
Definition package P V n a j b:=BEx (capacity (Succ (limit P V)))
 (point (rename_parameters Datatypes.S P) (shift_term V) (shift_term n) (shift_term a) (shift_term j) (shift_term b) (Var 0)).
Lemma point_bounded P V n a j b K : bounded (point P V n a j b K).
Proof. apply bounded_and;[apply ArithmeticHeadPathProgram.model_bounded|apply ArithmeticHeadPathProgram.fact_bounded]. Qed.
Lemma package_bounded P V n a j b : bounded (package P V n a j b).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename P V n a j b K f : rename_formula f (point P V n a j b K)=point (rename_parameters f P) (rename_term f V) (rename_term f n) (rename_term f a) (rename_term f j) (rename_term f b) (rename_term f K).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.model_rename,ArithmeticHeadPathProgram.fact_rename,!limit_rename;reflexivity. Qed.
Lemma point_subst P V n a j b K f : subst_formula f (point P V n a j b K)=point (subst_parameters f P) (subst_term f V) (subst_term f n) (subst_term f a) (subst_term f j) (subst_term f b) (subst_term f K).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticHeadPathProgram.model_subst,ArithmeticHeadPathProgram.fact_subst,!limit_subst;reflexivity. Qed.
Lemma package_rename P V n a j b f : rename_formula f (package P V n a j b)=package (rename_parameters f P) (rename_term f V) (rename_term f n) (rename_term f a) (rename_term f j) (rename_term f b).
Proof. unfold package,BEx,capacity;cbn [rename_formula rename_term];rewrite point_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Definition introduce G P V n a j b K (BK:derives G (Le K (capacity (Succ (limit P V)))))
 (MK:derives G (ArithmeticHeadPathProgram.model (limit P V) (out_aux P) (Succ (out_aux_bound P)) K))
 (HF:derives G (ArithmeticHeadPathProgram.fact (limit P V) K n a j b)) : derives G (package P V n a j b).
Proof.
 apply (ex_intro _ _ K);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[exact BK|apply and_intro;assumption]. Defined.
Definition construct G P V H n k e t j u a b
 (HM:derives G (conditions P))
 (MH:derives G (ArithmeticHeadPathProgram.model V (source_aux P) (Succ (source_bound P)) H))
 (HK:derives G (Le k n))
 (HV:derives G (Le e (source_bound P)))
 (HS:derives G (scoped P n t))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HI:derives G (shifted P k e t a))
 (HO:derives G (shifted P k e u b)) : derives G (package P V (Add n e) a j b).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticHeadPathProgram.model_rename in PMH;cbn [rename_term] in PMH.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;cbn [rename_formula] in PHV;cbn [rename_term] in PHV.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite scoped_rename in PHS;cbn [rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticHeadPathProgram.fact_rename in PHF;cbn [rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite shifted_rename in PHI;cbn [rename_term] in PHI.
 pose proof (renaming _ _ Datatypes.S HO) as PHO;rewrite shifted_rename in PHO;cbn [rename_term] in PHO.
 pose proof (ArithmeticHeadPathProgram.exists_model G (limit P V) (out_aux P) (Succ (out_aux_bound P))) as D.
 unfold BEx,shift_term in D;cbn [rename_term] in D;rewrite ?limit_rename in D.
 eapply ex_elim;[exact D|].
 unfold shift_formula;rewrite package_rename.
 eapply introduce;[eapply and_left;apply here|eapply and_right;apply here|].
 eapply (ArithmeticHeadOffset.transport _ (rename_parameters Datatypes.S P));
 [apply under;exact PHM|apply under;exact PMH|eapply and_right;apply here|apply ArithmeticOrderDeductions.reflexive|apply under;exact PHK|apply under;exact PHV|apply under;exact PHS|apply under;exact PHF|apply under;exact PHI|apply under;exact PHO]. Defined.

End ArithmeticHeadOffsetModels.
