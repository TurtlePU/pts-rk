(** Construct all three predecessor offsets from original scopes. Bounds follow from actual offset facts, with no previous-offset existence premise. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftTotality ArithmeticWitnessAssignments.
Module ArithmeticOffsetSubstitutionWitnesses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax.

Definition one P k d t:=BEx (offset_bound P)
 (offset (rename_parameters Datatypes.S P) (shift_term k) (shift_term d) (shift_term t) (Var 0)).
Lemma one_rename P k d t f : rename_formula f (one P k d t)=one (rename_parameters f P) (rename_term f k) (rename_term f d) (rename_term f t).
Proof. unfold one,BEx;cbn [rename_formula];rewrite offset_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Definition one_intro G P k d t u (HF:derives G (offset P k d t u)) : derives G (one P k d t).
Proof. apply (ex_intro _ _ u);cbn [inst subst_formula subst_term replace_zero];rewrite offset_subst,parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero].
 apply and_intro;[exact (field G P k d t u 3 HF)|exact HF]. Defined.
Definition construct_one G P n k d t (HM:derives G (conditions P)) (HD:derives G (Le d (source_bound P))) (HK:derives G (Le k n))
 (HF:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t])) : derives G (one P k d t).
Proof.
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G (source_bound P) (source_table P) (offset_bound P) (offset_syntax P) (offset_table P) d n k t
 (source_model G P HM) (ArithmeticOffsetShiftCoherenceSetup.original_model G (coherence P) (coherence_conditions G P HM))
 (ArithmeticOffsetShiftCoherenceSetup.offset_model G (coherence P) (coherence_conditions G P HM)) (offset_capacity G P HM) HD HK HF)|].
 unfold shift_formula;rewrite one_rename;eapply one_intro;eapply and_right;eapply and_right;apply here. Defined.
Definition previous P k d u t s v h x:=And (offset P k d u v) (And (offset P (Succ k) d t h) (offset P k d s x)).
Definition package P k d u t s:=exists_block 3 (offset_bound P)
 (previous (up_parameters 3 P) (up 3 k) (up 3 d) (up 3 u) (up 3 t) (up 3 s) (Var 2) (Var 1) (Var 0)).
Lemma previous_bounded P k d u t s v h x : bounded (previous P k d u t s v h x).
Proof. unfold previous,offset;apply bounded_and;[apply ArithmeticOffsetShiftProgram.fact_bounded|apply bounded_and;apply ArithmeticOffsetShiftProgram.fact_bounded]. Qed.
Lemma package_bounded P k d u t s : bounded (package P k d u t s).
Proof. apply exists_bounded,previous_bounded. Qed.
Lemma previous_rename P k d u t s v h x f : rename_formula f (previous P k d u t s v h x)=
 previous (rename_parameters f P) (rename_term f k) (rename_term f d) (rename_term f u) (rename_term f t) (rename_term f s) (rename_term f v) (rename_term f h) (rename_term f x).
Proof. unfold previous;cbn [rename_formula];rewrite !offset_rename;reflexivity. Qed.
Lemma previous_subst P k d u t s v h x f : subst_formula f (previous P k d u t s v h x)=
 previous (subst_parameters f P) (subst_term f k) (subst_term f d) (subst_term f u) (subst_term f t) (subst_term f s) (subst_term f v) (subst_term f h) (subst_term f x).
Proof. unfold previous;cbn [subst_formula];rewrite !offset_subst;reflexivity. Qed.
Lemma package_rename P k d u t s f : rename_formula f (package P k d u t s)=package (rename_parameters f P) (rename_term f k) (rename_term f d) (rename_term f u) (rename_term f t) (rename_term f s).
Proof. unfold package;rewrite block_rename,previous_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition introduce G P k d u t s v h x (HV:derives G (offset P k d u v)) (HH:derives G (offset P (Succ k) d t h)) (HT:derives G (offset P k d s x)) : derives G (package P k d u t s).
Proof. unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun z=>match z with 0=>x|1=>h|_=>v end)).
 - intros [|[|[|z]]] Hz;try lia;[exact (field G P k d s x 3 HT)|exact (field G P (Succ k) d t h 3 HH)|exact (field G P k d u v 3 HV)].
 - rewrite previous_subst,parameters_assign,!assign_up;cbn [subst_term];apply and_intro;[exact HV|apply and_intro;assumption]. Defined.
Definition from_two G P n k d u t s v h
 (HM:derives G (conditions P))
 (HD:derives G (Le d (source_bound P)))
 (HK:derives G (Le k n))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;s]))
 (HV:derives G (offset P k d u v))
 (HH:derives G (offset P (Succ k) d t h)) : derives G (package P k d u t s).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;cbn [map rename_term] in PHD.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [map rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S SS) as PSS;rewrite fact_rename in PSS;cbn [map rename_term] in PSS.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite offset_rename in PHV;cbn [map rename_term] in PHV.
 pose proof (renaming _ _ Datatypes.S HH) as PHH;rewrite offset_rename in PHH;cbn [map rename_term] in PHH.
 eapply ex_elim;[exact (construct_one G P n k d s HM HD HK SS)|].
 unfold shift_formula;rewrite package_rename.
 eapply introduce;[apply under;exact PHV|apply under;exact PHH|eapply and_right;apply here]. Defined.
Definition from_one G P n k d u t s v
 (HM:derives G (conditions P))
 (HD:derives G (Le d (source_bound P)))
 (HK:derives G (Le k n))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;s]))
 (HV:derives G (offset P k d u v)) : derives G (package P k d u t s).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;cbn [map rename_term] in PHD.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [map rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S ST) as PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (renaming _ _ Datatypes.S SS) as PSS;rewrite fact_rename in PSS;cbn [map rename_term] in PSS.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite offset_rename in PHV;cbn [map rename_term] in PHV.
 eapply ex_elim;[exact (construct_one G P (Succ n) (Succ k) d t HM HD (successor_monotone G k n HK) ST)|].
 unfold shift_formula;rewrite package_rename.
 eapply from_two;[apply under;exact PHM|apply under;exact PHD|apply under;exact PHK|apply under;exact PSS|apply under;exact PHV|eapply and_right;apply here]. Defined.
Definition construct G P n k d u t s
 (HM:derives G (conditions P))
 (HD:derives G (Le d (source_bound P)))
 (HK:derives G (Le k n))
 (SU:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;u]))
 (ST:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;t]))
 (SS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;s])) : derives G (package P k d u t s).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;cbn [map rename_term] in PHD.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [map rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S SU) as PSU;rewrite fact_rename in PSU;cbn [map rename_term] in PSU.
 pose proof (renaming _ _ Datatypes.S ST) as PST;rewrite fact_rename in PST;cbn [map rename_term] in PST.
 pose proof (renaming _ _ Datatypes.S SS) as PSS;rewrite fact_rename in PSS;cbn [map rename_term] in PSS.
 eapply ex_elim;[exact (construct_one G P n k d u HM HD HK SU)|].
 unfold shift_formula;rewrite package_rename.
 eapply from_one;[apply under;exact PHM|apply under;exact PHD|apply under;exact PHK|apply under;exact PST|apply under;exact PSS|eapply and_right;apply here]. Defined.

End ArithmeticOffsetSubstitutionWitnesses.
