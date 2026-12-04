(** A rooted representation is stable under every original binder lift.
    The successor witness is constructed in fixed finite carriers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticLiftedEnvironmentSyntax ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentNext ArithmeticWorkerEnvironmentState.
Module ArithmeticWorkerEnvironmentStep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticWorkerEnvironmentState.ArithmeticWorkerEnvironmentState.
Definition step P n F:=BEx (target_bound P)
 (And (envshift (rename_parameters Datatypes.S P) (shift_term F) (Var 0))
 (state (rename_parameters Datatypes.S P) (Succ (shift_term n)) (lifted (Var 0)))).
Lemma step_bounded P n F : bounded (step P n F).
Proof. apply bounded_ex,bounded_and;[apply fact_bounded|apply state_bounded]. Qed.
Lemma step_rename P n F f : rename_formula f (step P n F)=step (rename_parameters f P) (rename_term f n) (rename_term f F).
Proof. unfold step,BEx;cbn [rename_formula rename_term];rewrite envshift_rename,state_rename,parameters_shift,!rename_shift;cbn [rename_term lift_rename];rewrite lifted_rename,!rename_shift;reflexivity. Qed.
Lemma step_subst P n F f : subst_formula f (step P n F)=step (subst_parameters f P) (subst_term f n) (subst_term f F).
Proof. unfold step,BEx;cbn [subst_formula subst_term];rewrite envshift_subst,state_subst,parameters_lift,!lift_shift;cbn [subst_term lift_subst];rewrite lifted_subst,!lift_shift;reflexivity. Qed.
Definition introduce G P n F D (HE:derives G (envshift P F D)) (HS:derives G (state P (Succ n) (lifted D))) : derives G (step P n F).
Proof.
 apply (ex_intro _ _ D);cbn [inst subst_formula subst_term replace_zero];rewrite envshift_subst,state_subst,parameters_inst;cbn [subst_term replace_zero];rewrite !instantiate_shift_term,lifted_subst.
 apply and_intro;[apply reflects;exact (field_bound G (target_table P) (Succ (target_bound P)) (slot EnvShift) [F;D] 1 HE)|apply and_intro;assumption].
Defined.
Definition from_next G P n F d h l E
 (BD:derives G (Le (Succ d) (base_bound P))) (HD:derives G (Le d (Succ n)))
 (HS:derives G (source_scoped P h l E)) (HN:derives G (ArithmeticIteratedEnvironmentNext.next P d h l E F)) : derives G (step P n F).
Proof.
 pose proof (renaming _ _ Datatypes.S BD) as PD;cbn [rename_formula rename_term] in PD.
 pose proof (renaming _ _ Datatypes.S HD) as PH;cbn [rename_formula rename_term] in PH.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite source_scoped_rename in PS.
 eapply ex_elim;[exact HN|].
 unfold shift_formula;rewrite step_rename.
 eapply introduce;[eapply and_left;eapply and_right;eapply and_right;apply here|].
 eapply ArithmeticWorkerEnvironmentState.introduce;
 [apply under;exact PD|apply successor_monotone;apply under;exact PH|apply under;exact PS|eapply and_left;eapply and_right;apply here].
Defined.
Definition from_root G P n F d h l E (HM:derives G (conditions P))
 (BC:derives G (Le (Succ (Succ n)) (base_bound P)))
 (HD:derives G (Le d (Succ n))) (HS:derives G (source_scoped P h l E))
 (HR:derives G (represented P d E F)) : derives G (step P n F).
Proof.
 assert (BD:derives G (Le (Succ d) (base_bound P))) by (eapply transitive;[apply successor_monotone;exact HD|exact BC]).
 exact (from_next G P n F d h l E BD HD HS (ArithmeticIteratedEnvironmentNext.construct_next G P d h l E F HM BD HS HR)).
Defined.
Definition construct G P n F (HM:derives G (conditions P))
 (BC:derives G (Le (Succ (Succ n)) (base_bound P))) (HS:derives G (state P n F)) : derives G (step P n F).
Proof.
 pose proof (push 4 (witness_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 4 (witness_bound P) G _ BC) as PC;unfold raise in PC;cbn [rename_formula rename_term] in PC.
 unfold state in HS;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HS].
 unfold raise;rewrite step_rename.
 eapply from_root;[apply under;exact PM|apply under;exact PC|eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticWorkerEnvironmentStep.
Print Assumptions ArithmeticWorkerEnvironmentStep.construct.
