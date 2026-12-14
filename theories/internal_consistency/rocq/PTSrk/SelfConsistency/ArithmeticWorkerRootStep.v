(** Preserve source-indexed roots through actual binder computations.
    Destination shifts are recovered by their literal head bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticDomainDeductions ArithmeticClauseFormula
 ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax
 ArithmeticSourceDepthState ArithmeticSourceDepthExport ArithmeticEnvironmentShiftRecovery
 ArithmeticEnvironmentLength ArithmeticLiftedEnvironmentSyntax ArithmeticCallEnvelope
 ArithmeticWorkerRootState ArithmeticWorkerRootBounds.
Module ArithmeticWorkerRootStep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticWorkerRootBounds.ArithmeticWorkerRootBounds.
Ltac retain d := refine (weaken _ _ _ _ d);
 let A:=fresh "formula" in let HA:=fresh "membership" in
 intros A HA;cbn [map In] in *;tauto.
Definition point P C e W T n (E:term) F X Y:=And (ArithmeticHereditaryFacts.fact T (Succ W) EnvShift [F;Y])
 (ArithmeticWorkerRootState.state P C e W T (Succ n) (lifted X) (lifted Y)).
Definition step P C e W T n E F X:=BEx W
 (point (rename_parameters S P) (shift_term C) (shift_term e) (shift_term W) (shift_term T)
 (shift_term n) (shift_term E) (shift_term F) (shift_term X) (Var 0)).
Lemma point_bounded P C e W T n E F X Y : bounded (point P C e W T n E F X Y).
Proof. apply bounded_and;[apply fact_bounded|apply ArithmeticWorkerRootState.state_bounded]. Qed.
Lemma step_bounded P C e W T n E F X : bounded (step P C e W T n E F X).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename P C e W T n E F X Y f : rename_formula f (point P C e W T n E F X Y)=point
 (rename_parameters f P) (rename_term f C) (rename_term f e) (rename_term f W) (rename_term f T)
 (rename_term f n) (rename_term f E) (rename_term f F) (rename_term f X) (rename_term f Y).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.fact_rename,ArithmeticWorkerRootState.state_rename,!lifted_rename;reflexivity. Qed.
Lemma point_subst P C e W T n E F X Y f : subst_formula f (point P C e W T n E F X Y)=point
 (subst_parameters f P) (subst_term f C) (subst_term f e) (subst_term f W) (subst_term f T)
 (subst_term f n) (subst_term f E) (subst_term f F) (subst_term f X) (subst_term f Y).
Proof. unfold point,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite fact_subst,ArithmeticWorkerRootState.state_subst,!lifted_subst;reflexivity. Qed.
Lemma step_rename P C e W T n E F X f : rename_formula f (step P C e W T n E F X)=step
 (rename_parameters f P) (rename_term f C) (rename_term f e) (rename_term f W) (rename_term f T)
 (rename_term f n) (rename_term f E) (rename_term f F) (rename_term f X).
Proof. unfold step,BEx;cbn [rename_formula];rewrite point_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma step_subst P C e W T n E F X f : subst_formula f (step P C e W T n E F X)=step
 (subst_parameters f P) (subst_term f C) (subst_term f e) (subst_term f W) (subst_term f T)
 (subst_term f n) (subst_term f E) (subst_term f F) (subst_term f X).
Proof. unfold step,BEx;cbn [subst_formula];rewrite point_subst,parameters_lift,!lift_shift;reflexivity. Qed.
Definition introduce G P C e W T n E F X Y (HP:derives G (point P C e W T n E F X Y)) : derives G (step P C e W T n E F X).
Proof.
 apply (ex_intro _ _ Y);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;[|exact HP].
 apply reflects;exact (field_bound G T (Succ W) (slot EnvShift) [F;Y] 1 (and_left _ _ _ HP)).
Defined.
Definition from_export G P C e B R W T n E F X k
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (BX:derives G (Le (lifted X) C))
 (SX:derives G (ArithmeticHereditaryFacts.fact T (Succ W) EnvScope [Succ n;Succ k;lifted X]))
 (HY:derives G (ArithmeticSourceDepthExport.certificate P e (Succ k) W T F)) : derives G (step P C e W T n E F X).
Proof.
 pose proof (renaming _ _ S MW) as PW;rewrite ArithmeticHereditaryFacts.model_rename in PW.
 pose proof (renaming _ _ S BX) as PX;cbn [rename_formula] in PX;rewrite lifted_rename in PX.
 pose proof (renaming _ _ S SX) as PS;rewrite ArithmeticHereditaryFacts.fact_rename in PS;cbn [map rename_term] in PS;rewrite lifted_rename in PS.
 eapply ex_elim;[exact HY|];unfold shift_formula;rewrite step_rename.
 eapply introduce;apply and_intro;[eapply and_left;eapply and_right;apply here|].
 eapply ArithmeticWorkerRootState.from_scope;[retain PW|retain PX|retain PS|do 2 eapply and_right;apply here].
Defined.
Definition from_point G P C e B R W T L n E F X k
 (MP:derives G (conditions P))
 (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (CS:derives G (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit W) B))
 (CD:derives G (Le (Exp (level 4 (ArithmeticSourceDepthExport.budget e L))) W))
 (CK:derives G (Le (Succ (Succ C)) (base_bound P)))
 (CO:derives G (Le (source_original C) B))
 (CW:derives G (Le (source_worker C) W))
 (CZ:derives G (Le (invoke Natural [Zero;Zero]) B))
 (CV:derives G (Le (variable_head C) B))
 (CH:derives G (Le (scope_head C) W))
 (HL:derives G (Le C (Exp L)))
 (BX:derives G (Le (lifted X) C))
 (HX:derives G (ArithmeticHereditaryFacts.fact T (Succ W) EnvShift [E;X]))
 (HN:derives G (Le n C)) (HE:derives G (Le E C)) (HK:derives G (Le k C))
 (HP:derives G (ArithmeticWorkerRootState.point P e W T n E F k)) : derives G (step P C e W T n E F X).
Proof.
 pose proof (and_left _ _ _ HP) as SE.
 eapply from_export;[exact MW|exact BX| |].
 - exact (source_lift G C B R W T n k E X MR MW CO CW CZ CV CH HN HK HE BX SE HX).
 - eapply ArithmeticSourceDepthExport.next;[exact MP|exact MR|exact MW|exact CS|exact CD| |eapply and_right;exact HP|].
   + eapply transitive;[apply successor_monotone,successor_monotone;exact HK|exact CK].
   + eapply ArithmeticEnvironmentLength.logarithmic;[exact MW|exact SE|eapply transitive;[exact HE|exact HL]].
Defined.
Definition construct G P C e B R W T L n E F X
 (MP:derives G (conditions P))
 (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (CS:derives G (Le (ArithmeticEnvironmentShiftRecovery.syntax_limit W) B))
 (CD:derives G (Le (Exp (level 4 (ArithmeticSourceDepthExport.budget e L))) W))
 (CK:derives G (Le (Succ (Succ C)) (base_bound P)))
 (CO:derives G (Le (source_original C) B))
 (CW:derives G (Le (source_worker C) W))
 (CZ:derives G (Le (invoke Natural [Zero;Zero]) B))
 (CV:derives G (Le (variable_head C) B))
 (CH:derives G (Le (scope_head C) W))
 (HL:derives G (Le C (Exp L)))
 (BX:derives G (Le (lifted X) C))
 (HX:derives G (ArithmeticHereditaryFacts.fact T (Succ W) EnvShift [E;X]))
 (HN:derives G (Le n C))
 (HS:derives G (ArithmeticWorkerRootState.state P C e W T n E F)) : derives G (step P C e W T n E F X).
Proof.
 assert (HE:derives G (Le E C)) by (eapply and_left;exact HS).
 pose proof (renaming _ _ S MP) as PMP;rewrite conditions_rename in PMP.
 pose proof (renaming _ _ S MR) as PMR;rewrite model_rename in PMR.
 pose proof (renaming _ _ S MW) as PMW;rewrite ArithmeticHereditaryFacts.model_rename in PMW.
 pose proof (renaming _ _ S CS) as PCS;cbn [rename_formula] in PCS;rewrite ArithmeticEnvironmentShiftRecovery.syntax_limit_rename in PCS.
 pose proof (renaming _ _ S CD) as PCD;cbn [rename_formula rename_term] in PCD;rewrite level_rename,ArithmeticSourceDepthExport.budget_rename in PCD.
 pose proof (renaming _ _ S CK) as PCK;cbn [rename_formula rename_term] in PCK.
 pose proof (renaming _ _ S CO) as PCO;cbn [rename_formula] in PCO;rewrite source_original_rename in PCO.
 pose proof (renaming _ _ S CW) as PCW;cbn [rename_formula] in PCW;rewrite source_worker_rename in PCW.
 pose proof (renaming _ _ S CZ) as PCZ;cbn [rename_formula] in PCZ;rewrite invoke_rename in PCZ.
 pose proof (renaming _ _ S CV) as PCV;cbn [rename_formula] in PCV;rewrite variable_head_rename in PCV.
 pose proof (renaming _ _ S CH) as PCH;cbn [rename_formula] in PCH;rewrite scope_head_rename in PCH.
 pose proof (renaming _ _ S HL) as PHL;cbn [rename_formula rename_term] in PHL.
 pose proof (renaming _ _ S BX) as PBX;cbn [rename_formula] in PBX;rewrite lifted_rename in PBX.
 pose proof (renaming _ _ S HX) as PHX;rewrite ArithmeticHereditaryFacts.fact_rename in PHX;cbn [map rename_term] in PHX.
 pose proof (renaming _ _ S HN) as PHN;cbn [rename_formula] in PHN.
 pose proof (renaming _ _ S HE) as PHE;cbn [rename_formula] in PHE.
 eapply ex_elim;[eapply and_right;exact HS|];unfold shift_formula;rewrite step_rename.
 eapply from_point;[retain PMP|retain PMR|retain PMW|retain PCS|retain PCD|retain PCK|retain PCO|retain PCW|retain PCZ|retain PCV|retain PCH|retain PHL|retain PBX|retain PHX|retain PHN|retain PHE|eapply and_left;apply here|eapply and_right;apply here].
Defined.
End ArithmeticWorkerRootStep.
Print Assumptions ArithmeticWorkerRootStep.construct.
