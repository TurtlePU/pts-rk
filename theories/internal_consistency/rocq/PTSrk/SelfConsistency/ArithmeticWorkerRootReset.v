(** A beta reset constructs the literal destination Push and restarts the
    source-indexed invariant. Source scope supplies the arity bound used by
    identity construction; no target computation is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticDomainDeductions ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBetaRootResources ArithmeticBetaRootState ArithmeticWorkerRootState
 ArithmeticIdentityLogarithmicBounds ArithmeticSingleEnvironmentBounds ArithmeticEnvironmentLength.
Module ArithmeticWorkerRootReset.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticBetaRootResources.ArithmeticBetaRootResources.
Definition root_exponent e L:=level 3 (exponent e L).
Lemma root_exponent_rename e L f : rename_term f (root_exponent e L)=root_exponent (rename_term f e) (rename_term f L).
Proof. unfold root_exponent;rewrite level_rename,exponent_rename;reflexivity. Qed.
Lemma root_exponent_subst e L f : subst_term f (root_exponent e L)=root_exponent (subst_term f e) (subst_term f L).
Proof. unfold root_exponent;rewrite level_subst,exponent_subst;reflexivity. Qed.
Definition point P C e W T n E z L F:=And (ArithmeticHereditaryFacts.fact T (Succ W) Push [Zero;Succ n;z;F])
 (ArithmeticWorkerRootState.state P C (root_exponent e L) W T n E F).
Definition certificate P C e W T n E z L:=BEx W
 (point (rename_parameters S P) (shift_term C) (shift_term e) (shift_term W) (shift_term T)
 (shift_term n) (shift_term E) (shift_term z) (shift_term L) (Var 0)).
Lemma point_bounded P C e W T n E z L F : bounded (point P C e W T n E z L F).
Proof. apply bounded_and;[apply fact_bounded|apply ArithmeticWorkerRootState.state_bounded]. Qed.
Lemma certificate_bounded P C e W T n E z L : bounded (certificate P C e W T n E z L).
Proof. apply bounded_ex,point_bounded. Qed.
Lemma point_rename P C e W T n E z L F f : rename_formula f (point P C e W T n E z L F)=point
 (rename_parameters f P) (rename_term f C) (rename_term f e) (rename_term f W) (rename_term f T)
 (rename_term f n) (rename_term f E) (rename_term f z) (rename_term f L) (rename_term f F).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHereditaryFacts.fact_rename,ArithmeticWorkerRootState.state_rename,root_exponent_rename;reflexivity. Qed.
Lemma point_subst P C e W T n E z L F f : subst_formula f (point P C e W T n E z L F)=point
 (subst_parameters f P) (subst_term f C) (subst_term f e) (subst_term f W) (subst_term f T)
 (subst_term f n) (subst_term f E) (subst_term f z) (subst_term f L) (subst_term f F).
Proof. unfold point,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite fact_subst,ArithmeticWorkerRootState.state_subst,root_exponent_subst;reflexivity. Qed.
Lemma certificate_rename P C e W T n E z L f : rename_formula f (certificate P C e W T n E z L)=certificate
 (rename_parameters f P) (rename_term f C) (rename_term f e) (rename_term f W) (rename_term f T)
 (rename_term f n) (rename_term f E) (rename_term f z) (rename_term f L).
Proof. unfold certificate,BEx;cbn [rename_formula];rewrite point_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma certificate_subst P C e W T n E z L f : subst_formula f (certificate P C e W T n E z L)=certificate
 (subst_parameters f P) (subst_term f C) (subst_term f e) (subst_term f W) (subst_term f T)
 (subst_term f n) (subst_term f E) (subst_term f z) (subst_term f L).
Proof. unfold certificate,BEx;cbn [subst_formula];rewrite point_subst,parameters_lift,!lift_shift;reflexivity. Qed.
Definition introduce G P C e W T n E z L F (HP:derives G (point P C e W T n E z L F)) : derives G (certificate P C e W T n E z L).
Proof.
 apply (ex_intro _ _ F);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;[|exact HP].
 apply reflects;exact (field_bound G T (Succ W) (slot Push) [Zero;Succ n;z;F] 3 (and_left _ _ _ HP)).
Defined.
Definition from_beta G P C e B R W T n E z L Z
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (BE:derives G (Le E C))
 (SE:derives G (ArithmeticHereditaryFacts.fact T (Succ W) EnvScope [n;Succ n;E]))
 (HF:derives G (ArithmeticBetaRootState.certificate P e (Succ n) W T (Succ n) z L Z)) :
 derives G (certificate P C e W T n E z L).
Proof.
 pose proof (renaming _ _ S MW) as PW;rewrite ArithmeticHereditaryFacts.model_rename in PW.
 pose proof (renaming _ _ S BE) as PE;cbn [rename_formula] in PE.
 pose proof (renaming _ _ S SE) as PS;rewrite ArithmeticHereditaryFacts.fact_rename in PS;cbn [map rename_term] in PS.
 eapply ex_elim;[exact HF|];unfold shift_formula;rewrite certificate_rename.
 eapply introduce;apply and_intro;[do 2 eapply and_left;eapply and_right;apply here|].
 eapply ArithmeticWorkerRootState.from_scope;[relax PW|relax PE|relax PS|do 2 eapply and_right;apply here].
Defined.
Definition construct G P C e B R W T n E z L Z
 (MP:derives G (conditions P)) (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (BS:derives G (Le B (base_bound P))) (WS:derives G (Le W (source_bound P)))
 (KB:derives G (Le (Exp (ArithmeticIdentityLogarithmicBounds.logarithm L)) B))
 (CW:derives G (Le (ArithmeticSingleEnvironmentBounds.limit (data L Z)) W))
 (BE:derives G (Le E C)) (HL:derives G (Le C (Exp L)))
 (SE:derives G (ArithmeticHereditaryFacts.fact T (Succ W) EnvScope [n;Succ n;E]))
 (BZ:derives G (Le z Z)) (SZ:derives G (fact R (Succ B) Scope [Succ n;z]))
 (HZ:derives G (envelope e Z)) : derives G (certificate P C e W T n E z L).
Proof.
 eapply from_beta;[exact MW|exact BE|exact SE|].
 eapply ArithmeticBetaRootState.construct;[exact MP|exact MR|exact MW|exact BS|exact WS|exact KB|exact CW| |exact BZ|exact SZ|exact HZ].
 eapply ArithmeticEnvironmentLength.logarithmic;[exact MW|exact SE|eapply transitive;[exact BE|exact HL]].
Defined.
End ArithmeticWorkerRootReset.
Print Assumptions ArithmeticWorkerRootReset.construct.
