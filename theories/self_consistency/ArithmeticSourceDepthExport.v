(** Export constructed depth-controlled lifts to a prescribed worker.
    Neither destination capacity contains the temporary iteration carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticDomainDeductions
 ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticPolynomialShiftEnvelope
 ArithmeticEnvironmentShiftPolynomial ArithmeticEnvironmentLiftBudget ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticSourceDepthState
 ArithmeticSourceDepthBounds ArithmeticSourceDepthLift ArithmeticEnvironmentShiftRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes.
Module ArithmeticSourceDepthExport.
Import ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticSourceDepthState.ArithmeticSourceDepthState.
Definition budget e L:=Add (numeral 5) (ArithmeticEnvironmentLiftBudget.polynomial e (Add L L)).
Lemma budget_rename e L f : rename_term f (budget e L)=budget (rename_term f e) (rename_term f L).
Proof. unfold budget;cbn [rename_term];rewrite ArithmeticEnvironmentLiftBudget.polynomial_rename;reflexivity. Qed.
Lemma budget_subst e L f : subst_term f (budget e L)=budget (subst_term f e) (subst_term f L).
Proof. unfold budget;cbn [subst_term];rewrite ArithmeticEnvironmentLiftBudget.polynomial_subst;reflexivity. Qed.
Definition budget_small G e L : derives G (Le (numeral 5) (budget e L)).
Proof. apply extend_right. Defined.
Definition state_envelope G P e k F L (MP:derives G (conditions P))
 (HS:derives G (state P e k F)) (HK:derives G (Le (Exp k) L)) : derives G (envelope (budget e L) F).
Proof. eapply enlarge;[apply extend_left|exact (ArithmeticSourceDepthBounds.state_bound G P e k F L MP HS HK)]. Defined.
Definition head_bound G b F Y (HB:derives G (Le (numeral 5) b))
 (HF:derives G (envelope b F)) (HY:derives G (Le Y (Mul F F))) :
 derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [F;Y]) (Exp (level 4 b))).
Proof.
 eapply transitive with (t:=Add
  (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [F;Y]) (numeral 16));[apply extend_right|].
 change (derives G (envelope (level 3 (next b))
  (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvShift [F;Y]))).
 apply call_envelope;[eapply transitive;[exact HB|apply next_increases]|].
 split;[eapply enlarge;[apply next_increases|exact HF]|split;[|exact tt]].
 eapply ArithmeticPolynomialShiftEnvelope.below;[exact HY|apply ArithmeticPolynomialShiftEnvelope.square;exact HF].
Defined.
Definition point P e j D Q F Y:=And
 (ArithmeticHereditaryFacts.fact Q (Succ D) ArithmeticHereditaryProgram.EnvShift [F;Y])
 (state P e j (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Definition certificate P e j D Q F:=BEx D
 (point (rename_parameters S P) (shift_term e) (shift_term j) (shift_term D) (shift_term Q) (shift_term F) (Var 0)).
Lemma point_bounded P e j D Q F Y : bounded (point P e j D Q F Y).
Proof. apply bounded_and;[apply fact_bounded|apply state_bounded]. Qed.
Lemma certificate_bounded P e j D Q F : bounded (certificate P e j D Q F).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename P e j D Q F Y f : rename_formula f (point P e j D Q F Y)=point
 (rename_parameters f P) (rename_term f e) (rename_term f j) (rename_term f D) (rename_term f Q) (rename_term f F) (rename_term f Y).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.fact_rename,state_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Lemma point_subst P e j D Q F Y f : subst_formula f (point P e j D Q F Y)=point
 (subst_parameters f P) (subst_term f e) (subst_term f j) (subst_term f D) (subst_term f Q) (subst_term f F) (subst_term f Y).
Proof. unfold point,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite fact_subst,state_subst,ArithmeticLiftedEnvironmentSyntax.lifted_subst;reflexivity. Qed.
Lemma certificate_rename P e j D Q F f : rename_formula f (certificate P e j D Q F)=certificate
 (rename_parameters f P) (rename_term f e) (rename_term f j) (rename_term f D) (rename_term f Q) (rename_term f F).
Proof. unfold certificate,BEx;cbn [rename_formula];rewrite point_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma certificate_subst P e j D Q F f : subst_formula f (certificate P e j D Q F)=certificate
 (subst_parameters f P) (subst_term f e) (subst_term f j) (subst_term f D) (subst_term f Q) (subst_term f F).
Proof. unfold certificate,BEx;cbn [subst_formula];rewrite point_subst,parameters_lift,!lift_shift;reflexivity. Qed.
Definition introduce G P e j D Q F Y
 (HY:derives G (ArithmeticHereditaryFacts.fact Q (Succ D) ArithmeticHereditaryProgram.EnvShift [F;Y]))
 (SY:derives G (state P e j (ArithmeticLiftedEnvironmentSyntax.lifted Y))) : derives G (certificate P e j D Q F).
Proof.
 apply (ex_intro _ _ Y);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro.
 - apply reflects;exact (field_bound G Q (Succ D) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [F;Y] 1 HY).
 - apply and_intro;assumption.
Defined.
Definition export_shift G P W T D Q b F Y
 (MP:derives G (conditions P)) (MR:derives G (model W T (Succ W)))
 (MW:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (CS:derives G (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit D) W))
 (CD:derives G (Le (Exp (level 4 b)) D))
 (HB:derives G (Le (numeral 5) b)) (HF:derives G (envelope b F))
 (HY:derives G (envshift P F Y)) :
 derives G (ArithmeticHereditaryFacts.fact Q (Succ D) ArithmeticHereditaryProgram.EnvShift [F;Y]).
Proof.
 eapply ArithmeticEnvironmentShiftRecovery.recover;
 [exact (original_model G P MP)|exact (target_model G P MP)|exact MR|exact MW|exact CS|exact HY|].
 eapply transitive;[eapply head_bound;[exact HB|exact HF|]|exact CD].
 exact (ArithmeticEnvironmentShiftPolynomial.bound G (completion_bound P) (target_bound P)
  (completion_table P) (target_table P) F Y (original_model G P MP) (target_model G P MP) HY).
Defined.
Definition from_lift G P e j W T D Q b F
 (MP:derives G (conditions P)) (MR:derives G (model W T (Succ W)))
 (MW:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (CS:derives G (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit D) W))
 (CD:derives G (Le (Exp (level 4 b)) D))
 (HB:derives G (Le (numeral 5) b)) (HF:derives G (envelope b F))
 (HL:derives G (ArithmeticSourceDepthLift.certificate P e j F)) : derives G (certificate P e j D Q F).
Proof.
 pose proof (renaming _ _ S MP) as PP;rewrite conditions_rename in PP.
 pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ S MW) as PW;rewrite ArithmeticHereditaryFacts.model_rename in PW.
 pose proof (renaming _ _ S CS) as PS;cbn [rename_formula] in PS;rewrite ArithmeticEnvironmentShiftRecovery.syntax_limit_rename in PS.
 pose proof (renaming _ _ S CD) as PD;cbn [rename_formula rename_term] in PD;rewrite level_rename in PD.
 pose proof (renaming _ _ S HB) as PB;cbn [rename_formula rename_term] in PB.
 pose proof (renaming _ _ S HF) as PF;rewrite envelope_rename in PF.
 eapply ex_elim;[exact HL|];unfold shift_formula;rewrite certificate_rename.
 eapply introduce;[|do 2 eapply and_right;apply here].
 eapply export_shift;[relax PP|relax PR|relax PW|relax PS|relax PD|relax PB|relax PF|
 eapply and_left;eapply and_right;apply here].
Defined.
Definition next G P e k W T D Q L F
 (MP:derives G (conditions P)) (MR:derives G (model W T (Succ W)))
 (MW:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (CS:derives G (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit D) W))
 (CD:derives G (Le (Exp (level 4 (budget e L))) D))
 (CK:derives G (Le (Succ (Succ k)) (base_bound P)))
 (HS:derives G (state P e k F)) (HK:derives G (Le (Exp k) L)) :
 derives G (certificate P e (Succ k) D Q F).
Proof.
 eapply from_lift;[exact MP|exact MR|exact MW|exact CS|exact CD|apply budget_small|
 exact (state_envelope G P e k F L MP HS HK)|exact (ArithmeticSourceDepthLift.construct G P e k F MP HS CK)].
Defined.
Definition first G P e k W T D Q n l E
 (MP:derives G (conditions P)) (MR:derives G (model W T (Succ W)))
 (MW:derives G (ArithmeticHereditaryFacts.model D T (Succ W) Q (Succ D)))
 (CS:derives G (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit D) W))
 (CD:derives G (Le (Exp (level 4 e)) D))
 (CB:derives G (Le (Succ Zero) (base_bound P)))
 (SE:derives G (source_scoped P n l E)) (HE:derives G (envelope e E))
 (HB:derives G (Le (numeral 5) e)) : derives G (certificate P e k D Q E).
Proof.
 eapply from_lift;[exact MP|exact MR|exact MW|exact CS|exact CD|exact HB|exact HE|
 exact (ArithmeticSourceDepthLift.first G P e k n l E MP SE HE CB)].
Defined.
End ArithmeticSourceDepthExport.
Print Assumptions ArithmeticSourceDepthExport.next.
Print Assumptions ArithmeticSourceDepthExport.first.
