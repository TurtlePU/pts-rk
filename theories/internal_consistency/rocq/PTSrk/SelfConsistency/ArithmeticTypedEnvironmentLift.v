(** Construct a full binder lift from the actual old environment scope.
    Its depth is one, so the rooted witness retains the OLD ambient bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentZero ArithmeticIteratedEnvironmentNext ArithmeticWorkerEnvironmentState ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations ArithmeticTypedEnvironmentRoots ArithmeticFactTransport.
Module ArithmeticTypedEnvironmentLift.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax.
Definition point P n k E X:=And (ArithmeticIteratedEnvironmentSyntax.envshift (lifts P) E X)
 (And (rooted P n (lifted X)) (ArithmeticIteratedEnvironmentSyntax.scoped (lifts P) (Succ n) (Succ k) (lifted X))).
Definition result P n k E:=BEx (ArithmeticIteratedEnvironmentSetup.target_bound (lifts P))
 (point (rename_parameters Datatypes.S P) (shift_term n) (shift_term k) (shift_term E) (Var 0)).
Lemma point_bounded P n k E X : bounded (point P n k E X).
Proof. apply bounded_and;[apply fact_bounded|apply bounded_and;[apply rooted_bounded|apply fact_bounded]]. Qed.
Lemma result_bounded P n k E : bounded (result P n k E).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename P n k E X f : rename_formula f (point P n k E X)=point
 (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f X).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticIteratedEnvironmentSyntax.envshift_rename,rooted_rename,
 ArithmeticIteratedEnvironmentSyntax.scoped_rename;cbn [rename_term];rewrite !lifted_rename;reflexivity. Qed.
Lemma point_subst P n k E X f : subst_formula f (point P n k E X)=point
 (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E) (subst_term f X).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticIteratedEnvironmentSyntax.envshift_subst,rooted_subst,
 ArithmeticIteratedEnvironmentSyntax.scoped_subst;cbn [subst_term];rewrite !lifted_subst;reflexivity. Qed.
Lemma result_rename P n k E f : rename_formula f (result P n k E)=result
 (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite point_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma result_subst P n k E f : subst_formula f (result P n k E)=result
 (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f E).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite point_subst,parameters_lift,!lift_shift;reflexivity. Qed.
Definition introduce G P n k E X (HP:derives G (point P n k E X)) : derives G (result P n k E).
Proof.
 apply (ex_intro _ _ X);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst,!instantiate_shift_term;
 cbn [subst_term replace_zero];apply and_intro;[|exact HP].
 apply reflects;exact (field_bound G _ _ (slot EnvShift) [E;X] 1 (and_left _ _ _ HP)).
Defined.
Definition from_next G P n k E
 (BD:derives G (Le (Succ Zero) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P))))
 (HS:derives G (ArithmeticIteratedEnvironmentSyntax.source_scoped (lifts P) n k E))
 (HX:derives G (ArithmeticIteratedEnvironmentNext.next (lifts P) Zero n k E E)) : derives G (result P n k E).
Proof.
 pose proof (renaming _ _ Datatypes.S BD) as PBD;cbn [rename_formula rename_term] in PBD.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticIteratedEnvironmentSyntax.source_scoped_rename in PHS.
 eapply ex_elim;[exact HX|].
 unfold shift_formula;rewrite result_rename.
 eapply introduce;apply and_intro;[eapply and_left;eapply and_right;eapply and_right;apply here|].
 apply and_intro.
 - eapply (ArithmeticWorkerEnvironmentState.introduce _ (lifts (rename_parameters Datatypes.S P))
    (shift_term n) (lifted (Var 0)) (Succ Zero) (shift_term n) (shift_term k) (shift_term E));
   [apply under;exact PBD|apply successor_monotone,zero|apply under;exact PHS|eapply and_left;eapply and_right;apply here].
 - eapply ArithmeticFactTransport.transport;[|eapply and_right;eapply and_right;eapply and_right;apply here].
   split;[apply ArithmeticEquality.successor;apply arithmetic,addition_zero|
    split;[apply ArithmeticEquality.successor;apply arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition construct G P n k E (HM:derives G (conditions P))
 (HE:derives G (ArithmeticTypedEnvironmentSyntax.scoped (source P) n k E)) : derives G (result P n k E).
Proof.
 assert (HS:derives G (ArithmeticIteratedEnvironmentSyntax.source_scoped (lifts P) n k E)).
 { exact (ArithmeticHereditaryCarrier.two_model_fact G _ _ _ _ _ _ _ _ EnvScope [n;k;E]
   (ArithmeticTypedEnvironmentRoots.worker_cover G P HM) (ArithmeticTypedEnvironmentRoots.syntax_cover G P HM)
   (ArithmeticHereditaryNormalSetup.original_model G (source P) (source_conditions G P HM))
   (ArithmeticWorkerConstructionOperations.root_original_model G P HM)
   (ArithmeticHereditaryNormalSetup.worker_model G (source P) (source_conditions G P HM))
   (ArithmeticWorkerConstructionOperations.root_source_model G P HM) HE). }
 assert (BD:derives G (Le (Succ Zero) (ArithmeticIteratedEnvironmentSetup.base_bound (lifts P)))).
 { eapply transitive;[apply successor_monotone,zero|exact (lift_depth_cover G P HM)]. }
 eapply from_next;[exact BD|exact HS|].
 exact (ArithmeticIteratedEnvironmentNext.construct_next G (lifts P) Zero n k E E (lift_conditions G P HM) BD HS
  (ArithmeticIteratedEnvironmentZero.zero_fact G (lifts P) n k E (lift_conditions G P HM) HS)).
Defined.
End ArithmeticTypedEnvironmentLift.
Print Assumptions ArithmeticTypedEnvironmentLift.construct.
