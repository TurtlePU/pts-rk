(** The initial full lift seeds the same source-indexed root invariant used
    by binder steps and beta resets. The iteration helper is kept separate
    from the prescribed transport worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticDomainDeductions ArithmeticClauseFormula ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticOffsetEnvironmentSetup ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax ArithmeticSourceDepthExport ArithmeticEnvironmentShiftRecovery ArithmeticWorkerRootState
 ArithmeticLiftedEnvironmentSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope.
Module ArithmeticWorkerRootFirst.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition point P C e W T n E Y:=And (ArithmeticHereditaryFacts.fact T (Succ W) EnvShift [E;Y])
 (ArithmeticWorkerRootState.state P C e W T n E (lifted Y)).
Definition certificate P C e W T n E:=BEx W
 (point (rename_parameters S P) (shift_term C) (shift_term e) (shift_term W) (shift_term T)
 (shift_term n) (shift_term E) (Var 0)).
Lemma point_bounded P C e W T n E Y : bounded (point P C e W T n E Y).
Proof. apply bounded_and;[apply fact_bounded|apply ArithmeticWorkerRootState.state_bounded]. Qed.
Lemma certificate_bounded P C e W T n E : bounded (certificate P C e W T n E).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename P C e W T n E Y f : rename_formula f (point P C e W T n E Y)=point
 (rename_parameters f P) (rename_term f C) (rename_term f e) (rename_term f W) (rename_term f T)
 (rename_term f n) (rename_term f E) (rename_term f Y).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.fact_rename,ArithmeticWorkerRootState.state_rename,lifted_rename;reflexivity. Qed.
Lemma point_subst P C e W T n E Y f : subst_formula f (point P C e W T n E Y)=point
 (subst_parameters f P) (subst_term f C) (subst_term f e) (subst_term f W) (subst_term f T)
 (subst_term f n) (subst_term f E) (subst_term f Y).
Proof. unfold point,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite fact_subst,ArithmeticWorkerRootState.state_subst,lifted_subst;reflexivity. Qed.
Lemma certificate_rename P C e W T n E f : rename_formula f (certificate P C e W T n E)=certificate
 (rename_parameters f P) (rename_term f C) (rename_term f e) (rename_term f W) (rename_term f T)
 (rename_term f n) (rename_term f E).
Proof. unfold certificate,BEx;cbn [rename_formula];rewrite point_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma certificate_subst P C e W T n E f : subst_formula f (certificate P C e W T n E)=certificate
 (subst_parameters f P) (subst_term f C) (subst_term f e) (subst_term f W) (subst_term f T)
 (subst_term f n) (subst_term f E).
Proof. unfold certificate,BEx;cbn [subst_formula];rewrite point_subst,parameters_lift,!lift_shift;reflexivity. Qed.
Definition introduce G P C e W T n E Y (HP:derives G (point P C e W T n E Y)) : derives G (certificate P C e W T n E).
Proof.
 apply (ex_intro _ _ Y);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;[|exact HP].
 apply reflects;exact (field_bound G T (Succ W) (slot EnvShift) [E;Y] 1 (and_left _ _ _ HP)).
Defined.
Definition from_lift G P C e B R W T n k E
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (BE:derives G (Le E C))
 (SE:derives G (ArithmeticHereditaryFacts.fact T (Succ W) EnvScope [n;k;E]))
 (HF:derives G (ArithmeticSourceDepthExport.certificate P e k W T E)) : derives G (certificate P C e W T n E).
Proof.
 pose proof (renaming _ _ S MW) as PW;rewrite ArithmeticHereditaryFacts.model_rename in PW.
 pose proof (renaming _ _ S BE) as PE;cbn [rename_formula] in PE.
 pose proof (renaming _ _ S SE) as PS;rewrite ArithmeticHereditaryFacts.fact_rename in PS;cbn [map rename_term] in PS.
 eapply ex_elim;[exact HF|];unfold shift_formula;rewrite certificate_rename.
 eapply introduce;apply and_intro;[eapply and_left;eapply and_right;apply here|].
 eapply ArithmeticWorkerRootState.from_scope;[relax PW|relax PE|relax PS|do 2 eapply and_right;apply here].
Defined.
Definition construct G P C e B R W T n k E
 (MP:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (BS:derives G (Le B (base_bound P))) (WS:derives G (Le W (source_bound P)))
 (CS:derives G (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit W) B))
 (CW:derives G (Le (Exp (level 4 e)) W)) (CB:derives G (Le (Succ Zero) (base_bound P)))
 (BE:derives G (Le E C)) (SE:derives G (ArithmeticHereditaryFacts.fact T (Succ W) EnvScope [n;k;E]))
 (HE:derives G (envelope e E)) (HB:derives G (Le (numeral 5) e)) : derives G (certificate P C e W T n E).
Proof.
 eapply from_lift;[exact MW|exact BE|exact SE|].
 eapply ArithmeticSourceDepthExport.first;[exact MP|exact MR|exact MW|exact CS|exact CW|exact CB| |exact HE|exact HB].
 eapply ArithmeticHereditaryCarrier.two_model_fact;[exact WS|exact BS|exact MR|
 exact (ArithmeticOffsetEnvironmentSetup.base_model G (offset_parameters P) (offset_conditions G P MP))|
 exact MW|exact (ArithmeticOffsetEnvironmentSetup.source_model G (offset_parameters P) (offset_conditions G P MP))|exact SE].
Defined.
End ArithmeticWorkerRootFirst.
Print Assumptions ArithmeticWorkerRootFirst.construct.
