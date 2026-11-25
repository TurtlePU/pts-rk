(** Construct zero-offset identity maps and both consecutive mapped environments, with their original scope facts, envelopes and original EnvShift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax ArithmeticStructuralCallBounds ArithmeticOffsetEnvironmentCoherenceSyntax ArithmeticOffsetEnvironmentView ArithmeticHereditaryConstructors ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherence ArithmeticOffsetEnvironmentCoherenceNodes ArithmeticOffsetEnvironmentCoherence ArithmeticOffsetEnvironmentZero ArithmeticOffsetEnvironmentTotality ArithmeticWitnessAssignments ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallBounds.
Module ArithmeticOffsetEnvironmentBridge.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax.ArithmeticOffsetEnvironmentSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.
Import ArithmeticOffsetEnvironmentCoherenceSyntax.ArithmeticOffsetEnvironmentCoherenceSyntax.
Import ArithmeticOffsetEnvironmentCoherenceNodes.ArithmeticOffsetEnvironmentCoherenceNodes.
Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition zero_fact G P n k E (HM:derives G (conditions P)) (HF:derives G (source_scoped P n k E)) : derives G (mapped P Zero E E).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total G P Zero n k E HM (ArithmeticOrderDeductions.zero _ _) HF)|].
 unfold shift_formula;rewrite mapped_rename.
 match goal with |-derives ?C _=>assert (HZ:derives C (mapped (rename_parameters Datatypes.S P) Zero (shift_term E) (Var 0))) end.
 - eapply and_left;eapply and_right;eapply and_right;apply here.
 - eapply transport;[|exact HZ].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]].
   exact (ArithmeticOffsetEnvironmentZero.zero_identity _ _ _ _ (under _ _ _ PM) HZ).
Defined.
Definition one_shift G P n k E F (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HF:derives G (source_scoped P n k E)) (HU:derives G (mapped P (Succ Zero) E F)) : derives G (envshift P E F).
Proof. exact (ArithmeticOffsetEnvironmentCoherence.adjacent G P E Zero E F HM HC (zero_fact G P n k E HM HF) HU). Defined.
Definition output P d n k E F:=And (envelope (exponent P E) F) (And (mapped P d E F) (scoped P (Add n d) k F)).
Definition step_point P d n k E F H:=And (output P d n k E F) (And (output P (Succ d) n k E H) (envshift P F H)).
Definition step P d n k E:=exists_block 2 (map_bound P) (step_point (up_parameters 2 P) (up 2 d) (up 2 n) (up 2 k) (up 2 E) (Var 1) (Var 0)).
Lemma output_bounded P d n k E F : bounded (output P d n k E F).
Proof. apply bounded_and;[constructor|apply bounded_and;apply fact_bounded]. Qed.
Lemma output_rename P d n k E F f : rename_formula f (output P d n k E F)=output (rename_parameters f P) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold output;cbn [rename_formula];rewrite envelope_rename,exponent_rename,mapped_rename,scoped_rename;reflexivity. Qed.
Lemma output_subst P d n k E F f : subst_formula f (output P d n k E F)=output (subst_parameters f P) (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f F).
Proof. unfold output;cbn [subst_formula];rewrite ArithmeticNaturalTotality.ArithmeticNaturalTotality.envelope_subst,exponent_subst,mapped_subst,scoped_subst;reflexivity. Qed.
Lemma step_point_bounded P d n k E F H : bounded (step_point P d n k E F H).
Proof. apply bounded_and;[apply output_bounded|apply bounded_and;[apply output_bounded|apply fact_bounded]]. Qed.
Lemma step_bounded P d n k E : bounded (step P d n k E).
Proof. apply exists_bounded,step_point_bounded. Qed.
Lemma step_point_rename P d n k E F H f : rename_formula f (step_point P d n k E F H)=step_point (rename_parameters f P) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F) (rename_term f H).
Proof. unfold step_point;cbn [rename_formula];rewrite !output_rename,envshift_rename;reflexivity. Qed.
Lemma step_point_subst P d n k E F H f : subst_formula f (step_point P d n k E F H)=step_point (subst_parameters f P) (subst_term f d) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f F) (subst_term f H).
Proof. unfold step_point;cbn [subst_formula];rewrite !output_subst,envshift_subst;reflexivity. Qed.
Lemma step_rename P d n k E f : rename_formula f (step P d n k E)=step (rename_parameters f P) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold step;rewrite block_rename,step_point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition introduce_step G P d n k E F H (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HF:derives G (output P d n k E F)) (HH:derives G (output P (Succ d) n k E H)) : derives G (step P d n k E).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ HF)) as MF.
 pose proof (and_left _ _ _ (and_right _ _ _ HH)) as MH.
 unfold step;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>H|_=>F end)).
 - intros [|[|z]] Hz;try lia;[exact (map_field G P (Succ d) E H 2 MH)|exact (map_field G P d E F 2 MF)].
 - rewrite step_point_subst,parameters_assign,!assign_up;cbn [subst_term].
   apply and_intro;[exact HF|apply and_intro;[exact HH|exact (ArithmeticOffsetEnvironmentCoherence.adjacent G P E d F H HM HC MF MH)]].
Defined.
Definition after_first G P d n k E F (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HD:derives G (Le (Succ d) (base_bound P))) (HE:derives G (source_scoped P n k E)) (HF:derives G (output P d n k E F)) : derives G (step P d n k E).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite cover_rename in PC.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite output_rename in PF.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total G P (Succ d) n k E HM HD HE)|].
 unfold shift_formula;rewrite step_rename.
 eapply introduce_step;[apply under;exact PM|apply under;exact PC|apply under;exact PF|eapply and_right;apply here].
Defined.
Definition construct_step G P d n k E (HM:derives G (conditions P)) (HC:derives G (cover P))
 (HD:derives G (Le (Succ d) (base_bound P))) (HE:derives G (source_scoped P n k E)) : derives G (step P d n k E).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite cover_rename in PC.
 pose proof (renaming _ _ Datatypes.S HD) as PD.
 pose proof (renaming _ _ Datatypes.S HE) as PE;rewrite source_scoped_rename in PE.
 eapply ex_elim;[exact (ArithmeticOffsetEnvironmentTotality.map_total G P d n k E HM (ArithmeticCallBounds.forget_successor _ _ _ HD) HE)|].
 unfold shift_formula;rewrite step_rename.
 eapply after_first;[apply under;exact PM|apply under;exact PC|apply under;exact PD|apply under;exact PE|eapply and_right;apply here].
Defined.
Definition totality_universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (let P:=OffsetEnvironmentParameters (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) in Imp (conditions P) (Imp (Le (Var 0) (base_bound P)) (All (ArithmeticOffsetEnvironmentSyntax.property P (Var 0))))))))))))))))))).
Proof. do 14 apply all_intro;apply imp_intro,imp_intro;apply ArithmeticOffsetEnvironmentTotality.all_total;[apply under,here|apply here]. Defined.
Definition coherence_universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (let P:=OffsetEnvironmentParameters (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0) in Imp (conditions P) (Imp (cover P) (All (ArithmeticOffsetEnvironmentCoherenceSyntax.property P))))))))))))))))).
Proof. do 13 apply all_intro;apply imp_intro,imp_intro;apply ArithmeticOffsetEnvironmentCoherence.all_coherent;[apply under,here|apply here]. Defined.
End ArithmeticOffsetEnvironmentBridge.
Print Assumptions ArithmeticOffsetEnvironmentBridge.zero_fact.
Print Assumptions ArithmeticOffsetEnvironmentBridge.one_shift.
Print Assumptions ArithmeticOffsetEnvironmentBridge.construct_step.
Print Assumptions ArithmeticOffsetEnvironmentBridge.totality_universal.
Print Assumptions ArithmeticOffsetEnvironmentBridge.coherence_universal.
