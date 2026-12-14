(** Source-indexed roots for the complete worker transport. The source
    environment pays for its arity; the target representation retains its
    independent root envelope. All quantifiers are explicitly bounded. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticClauseFormula ArithmeticDigitSubstitution ArithmeticCallBounds ArithmeticExponentLaws ArithmeticCheckerFacts
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax
 ArithmeticSourceDepthState ArithmeticSourceDepthBounds ArithmeticEnvironmentLength
 ArithmeticEnvironmentLengthBounds ArithmeticEnvironmentLiftBudget ArithmeticPairEnvelope ArithmeticCallEnvelope.
Module ArithmeticWorkerRootState.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition point P e W T n E F k:=And (ArithmeticHereditaryFacts.fact T (Succ W) EnvScope [n;k;E])
 (ArithmeticSourceDepthState.state P e k F).
Definition state P C e W T n E F:=And (Le E C)
 (BEx C (point (rename_parameters S P) (shift_term e) (shift_term W) (shift_term T)
  (shift_term n) (shift_term E) (shift_term F) (Var 0))).
Lemma point_bounded P e W T n E F k : bounded (point P e W T n E F k).
Proof. apply bounded_and;[apply fact_bounded|apply ArithmeticSourceDepthState.state_bounded]. Qed.
Lemma state_bounded P C e W T n E F : bounded (state P C e W T n E F).
Proof. apply bounded_and;[constructor|apply bounded_ex,point_bounded]. Qed.
Lemma point_rename P e W T n E F k f : rename_formula f (point P e W T n E F k)=point
 (rename_parameters f P) (rename_term f e) (rename_term f W) (rename_term f T)
 (rename_term f n) (rename_term f E) (rename_term f F) (rename_term f k).
Proof. unfold point,ArithmeticHereditaryFacts.fact;cbn [rename_formula];rewrite fact_rename,ArithmeticSourceDepthState.state_rename;reflexivity. Qed.
Lemma point_subst P e W T n E F k f : subst_formula f (point P e W T n E F k)=point
 (subst_parameters f P) (subst_term f e) (subst_term f W) (subst_term f T)
 (subst_term f n) (subst_term f E) (subst_term f F) (subst_term f k).
Proof. unfold point,ArithmeticHereditaryFacts.fact;cbn [subst_formula];rewrite fact_subst,ArithmeticSourceDepthState.state_subst;reflexivity. Qed.
Lemma state_rename P C e W T n E F f : rename_formula f (state P C e W T n E F)=state
 (rename_parameters f P) (rename_term f C) (rename_term f e) (rename_term f W) (rename_term f T)
 (rename_term f n) (rename_term f E) (rename_term f F).
Proof. unfold state,BEx;cbn [rename_formula];rewrite point_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma state_subst P C e W T n E F f : subst_formula f (state P C e W T n E F)=state
 (subst_parameters f P) (subst_term f C) (subst_term f e) (subst_term f W) (subst_term f T)
 (subst_term f n) (subst_term f E) (subst_term f F).
Proof. unfold state,BEx;cbn [subst_formula];rewrite point_subst,parameters_lift,!lift_shift;reflexivity. Qed.
Definition introduce G P C e W T n E F k
 (HE:derives G (Le E C)) (HK:derives G (Le k C))
 (HP:derives G (point P e W T n E F k)) : derives G (state P C e W T n E F).
Proof.
 apply and_intro;[exact HE|].
 apply (ex_intro _ _ k);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst,parameters_inst;
 cbn [subst_term replace_zero];rewrite !instantiate_shift_term;apply and_intro;assumption.
Defined.
Definition arity_bound G B R W T n k E C
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (SE:derives G (ArithmeticHereditaryFacts.fact T (Succ W) EnvScope [n;k;E]))
 (HE:derives G (Le E C)) : derives G (Le k C).
Proof.
 eapply transitive;[|exact HE];eapply transitive;[|exact (ArithmeticEnvironmentLength.lower G B W R T n k E MW SE)].
 eapply transitive;apply forget_successor,ArithmeticExponentLaws.lower.
Defined.
Definition from_scope G P C e B R W T n E F k
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (HE:derives G (Le E C))
 (SE:derives G (ArithmeticHereditaryFacts.fact T (Succ W) EnvScope [n;k;E]))
 (HF:derives G (ArithmeticSourceDepthState.state P e k F)) : derives G (state P C e W T n E F).
Proof. eapply introduce;[exact HE|eapply arity_bound;[exact MW|exact SE|exact HE]|apply and_intro;assumption]. Defined.
Definition envelope_bound G P C e B R W T n E F L
 (MP:derives G (conditions P))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (HL:derives G (Le C (Exp L))) (HS:derives G (state P C e W T n E F)) :
 derives G (envelope (ArithmeticEnvironmentLiftBudget.polynomial e (Add L L)) F).
Proof.
 assert (HE:derives G (Le E (Exp L))) by (eapply transitive;[eapply and_left;exact HS|exact HL]).
 pose proof (renaming _ _ S MP) as PP;rewrite conditions_rename in PP.
 pose proof (renaming _ _ S MW) as PW;rewrite ArithmeticHereditaryFacts.model_rename in PW.
 pose proof (renaming _ _ S HE) as PE;cbn [rename_formula rename_term] in PE.
 eapply ex_elim;[eapply and_right;exact HS|].
 unfold shift_formula;rewrite envelope_rename,ArithmeticEnvironmentLiftBudget.polynomial_rename;cbn [rename_term].
 eapply ArithmeticSourceDepthBounds.from_source;
 [relax PP|do 2 eapply and_right;apply here|relax PW|eapply and_left;eapply and_right;apply here|relax PE].
Defined.
End ArithmeticWorkerRootState.
Print Assumptions ArithmeticWorkerRootState.state_bounded.
Print Assumptions ArithmeticWorkerRootState.from_scope.
Print Assumptions ArithmeticWorkerRootState.envelope_bound.
