(** Construct the next full binder lift with its original EnvShift and scope facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetEnvironmentSetup ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticIteratedEnvironmentSetup ArithmeticWitnessAssignments ArithmeticEnvironmentAppendShiftSyntax ArithmeticOffsetEnvironmentSyntax ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentIdentity ArithmeticOffsetEnvironmentTotality ArithmeticEnvironmentAppendTotality ArithmeticElementaryIdentitySyntax ArithmeticVariableListSyntax ArithmeticDomainDeductions ArithmeticLiftedEnvironmentSyntax ArithmeticHereditaryCarrier ArithmeticOffsetEnvironmentCoherence ArithmeticEnvironmentAppendShift ArithmeticCallBounds ArithmeticIteratedEnvironmentSuccessorSyntax ArithmeticEnvironmentAppendView ArithmeticIdentityEnvironmentViews ArithmeticIdentityEnvironmentFunctionality ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticIteratedEnvironmentSuccessorNodes ArithmeticOffsetEnvironmentZero ArithmeticIteratedEnvironmentConstruction ArithmeticIteratedEnvironmentZero ArithmeticIteratedEnvironmentSuccessor.
Module ArithmeticIteratedEnvironmentNext.
Import ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds.
Import ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Import ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Import ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.
Import ArithmeticIteratedEnvironmentSuccessorSyntax.ArithmeticIteratedEnvironmentSuccessorSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning.
Definition next P d n k E L:=BEx (target_bound P)
 (And (represented (rename_parameters Datatypes.S P) (Succ (shift_term d)) (shift_term E) (lifted (Var 0)))
 (And (envshift (rename_parameters Datatypes.S P) (shift_term L) (Var 0))
 (scoped (rename_parameters Datatypes.S P) (Succ (Add (shift_term n) (shift_term d))) (Succ (Add (shift_term k) (shift_term d))) (lifted (Var 0))))).
Lemma next_bounded P d n k E L : bounded (next P d n k E L).
Proof. apply bounded_ex,bounded_and;[apply represented_bounded|apply bounded_and;apply fact_bounded]. Qed.
Lemma next_rename P d n k E L f : rename_formula f (next P d n k E L)=next (rename_parameters f P) (rename_term f d) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f L).
Proof. unfold next,BEx;cbn [rename_formula rename_term];rewrite represented_rename,envshift_rename,scoped_rename,!rename_shift,parameters_shift;
 cbn [rename_term lift_rename];rewrite !lifted_rename,?rename_shift;reflexivity. Qed.
Definition introduce G P d n k E L D (HR:derives G (represented P (Succ d) E (lifted D)))
 (HS:derives G (envshift P L D)) (HC:derives G (scoped P (Succ (Add n d)) (Succ (Add k d)) (lifted D))) : derives G (next P d n k E L).
Proof.
 apply (ex_intro _ _ D);cbn [inst subst_formula subst_term replace_zero];rewrite represented_subst,envshift_subst,scoped_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term,!lifted_subst.
 apply and_intro;[apply reflects;exact (field_bound G (target_table P) (Succ (target_bound P)) (slot EnvShift) [L;D] 1 HS)|].
 apply and_intro;[exact HR|apply and_intro;assumption].
Defined.
Definition from_successor G P d n k E L H D (HE:derives G (Eq H (lifted D)))
 (HR:derives G (represented P (Succ d) E H)) (HC:derives G (scoped P (Add n (Succ d)) (Add k (Succ d)) H))
 (HS:derives G (envshift P L D)) : derives G (next P d n k E L).
Proof.
 eapply introduce;[exact (ArithmeticIteratedEnvironmentZero.output_equal G P (Succ d) E H (lifted D) HE HR)|exact HS|].
 eapply transport;[|exact HC].
 split;[apply arithmetic,addition_successor|split;[apply arithmetic,addition_successor|split;[exact HE|exact tt]]].
Defined.
Definition from_certificate G P d n k E L H (HM:derives G (conditions P))
 (HL:derives G (represented P d E L)) (HR:derives G (represented P (Succ d) E H))
 (HC:derives G (scoped P (Add n (Succ d)) (Add k (Succ d)) H)) : derives G (next P d n k E L).
Proof.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite represented_rename in PR;cbn [rename_term] in PR.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite scoped_rename in PC;cbn [rename_term] in PC.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentSuccessor.adjacent G P d E L H HM HL HR)|].
 unfold shift_formula;rewrite next_rename.
 eapply from_successor;[eapply and_left;eapply and_right;apply here|relax PR|relax PC|eapply and_right;eapply and_right;apply here].
Defined.
Definition construct_next G P d n k E L (HM:derives G (conditions P)) (HD:derives G (Le (Succ d) (base_bound P)))
 (HE:derives G (source_scoped P n k E)) (HL:derives G (represented P d E L)) : derives G (next P d n k E L).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HL) as PL;rewrite represented_rename in PL.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentConstruction.construct G P (Succ d) n k E HM HD HE)|].
 unfold shift_formula;rewrite next_rename.
 eapply from_certificate;[relax PM|relax PL|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition original_step G P d n k E L (HN:derives G (next P d n k E L)) : derives G
 (ArithmeticLiftedEnvironmentSyntax.certificate (target_bound P) (target_table P) (Add n d) (Add k d) L).
Proof.
 eapply ex_elim;[exact HN|].
 unfold shift_formula;rewrite ArithmeticLiftedEnvironmentSyntax.certificate_rename;cbn [rename_term].
 eapply ArithmeticLiftedEnvironmentSyntax.introduce.
 - eapply and_left;eapply and_right;eapply and_right;apply here.
 - eapply and_right;eapply and_right;eapply and_right;apply here.
Defined.
Definition lift_step G P d n k E L (HM:derives G (conditions P)) (HD:derives G (Le (Succ d) (base_bound P)))
 (HE:derives G (source_scoped P n k E)) (HL:derives G (represented P d E L)) : derives G
 (ArithmeticLiftedEnvironmentSyntax.certificate (target_bound P) (target_table P) (Add n d) (Add k d) L).
Proof. exact (original_step G P d n k E L (construct_next G P d n k E L HM HD HE HL)). Defined.
Definition totality_universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (let P:=IteratedEnvironmentParameters (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) in Imp (conditions P) (Imp (Le (Var 3) (base_bound P)) (Imp (source_scoped P (Var 2) (Var 1) (Var 0)) (ArithmeticIteratedEnvironmentSyntax.certificate P (Var 3) (Var 2) (Var 1) (Var 0)))))))))))))))))))))))))).
Proof. do 21 apply all_intro;apply imp_intro,imp_intro,imp_intro;apply ArithmeticIteratedEnvironmentConstruction.construct;[apply under,under,here|apply under,here|apply here]. Defined.
Definition next_universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (let P:=IteratedEnvironmentParameters (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) in Imp (conditions P) (Imp (Le (Succ (Var 4)) (base_bound P)) (Imp (source_scoped P (Var 3) (Var 2) (Var 1)) (Imp (represented P (Var 4) (Var 1) (Var 0)) (next P (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))))))))))))))))))))))))))).
Proof. do 22 apply all_intro;apply imp_intro,imp_intro,imp_intro,imp_intro;apply construct_next;[apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
End ArithmeticIteratedEnvironmentNext.
Print Assumptions ArithmeticIteratedEnvironmentNext.construct_next.
Print Assumptions ArithmeticIteratedEnvironmentNext.lift_step.
Print Assumptions ArithmeticIteratedEnvironmentNext.totality_universal.
Print Assumptions ArithmeticIteratedEnvironmentNext.next_universal.
