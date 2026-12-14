(** Bounded induction on the EXISTING iterated environment representation.
    All accumulated binder lifts share one affine exponent budget. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticDomainDeductions ArithmeticCallBounds ArithmeticClauseFormula
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentZero
 ArithmeticIteratedEnvironmentConstruction ArithmeticIteratedEnvironmentSuccessorSyntax ArithmeticIteratedEnvironmentSuccessor
 ArithmeticEnvironmentLiftBudget ArithmeticEnvironmentLiftEnvelope ArithmeticIteratedEnvironmentCodeSyntax
 ArithmeticWorkerEnvironmentState ArithmeticEnvironmentLength ArithmeticQuantifierBlocks.
Module ArithmeticIteratedEnvironmentCode.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup
 ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax
 ArithmeticEnvironmentLiftBudget.ArithmeticEnvironmentLiftBudget
 ArithmeticIteratedEnvironmentCodeSyntax.ArithmeticIteratedEnvironmentCodeSyntax.
Definition zero G P e E (MP:derives G (conditions P)) (HE:derives G (envelope e E)) :
 derives G (at_depth P e E Zero).
Proof.
 pose proof (renaming _ _ S MP) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S HE) as PE;rewrite envelope_rename in PE.
 unfold at_depth;cbn [shift_term rename_term];apply all_intro,imp_intro,imp_intro.
 eapply ArithmeticEnvironmentLiftEnvelope.equal.
 - apply symmetry;eapply ArithmeticIteratedEnvironmentZero.zero_identity;[relax PM|apply here].
 - apply initial;relax PE.
Defined.
Definition adjacent_bound G P e d E L H (MP:derives G (conditions P))
 (RL:derives G (represented P d E L)) (RH:derives G (represented P (Succ d) E H))
 (HL:derives G (result e d L)) : derives G (result e (Succ d) H).
Proof.
 pose proof (renaming _ _ S MP) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S HL) as PL;rewrite result_rename in PL.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentSuccessor.adjacent G P d E L H MP RL RH)|].
 unfold shift_formula;rewrite result_rename;cbn [rename_term].
 eapply ArithmeticEnvironmentLiftEnvelope.equal.
 - apply symmetry;eapply and_left;eapply and_right;apply here.
 - eapply ArithmeticEnvironmentLiftEnvelope.step.
   + eapply original_model;relax PM.
   + eapply target_model;relax PM.
   + eapply and_right;eapply and_right;apply here.
   + relax PL.
Defined.
Definition successor_value G P e d n k E H (MP:derives G (conditions P))
 (SE:derives G (source_scoped P n k E)) (HD:derives G (Le (Succ d) (base_bound P)))
 (HA:derives G (at_depth P e E d)) (RH:derives G (represented P (Succ d) E H)) :
 derives G (result e (Succ d) H).
Proof.
 pose proof (renaming _ _ S MP) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S HA) as PA;rewrite at_rename in PA.
 pose proof (renaming _ _ S RH) as PR;rewrite represented_rename in PR;cbn [rename_term] in PR.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentConstruction.construct G P d n k E MP
  (forget_successor G d (base_bound P) HD) SE)|].
 unfold shift_formula;rewrite result_rename;cbn [rename_term].
 eapply adjacent_bound;[relax PM|eapply and_left;eapply and_right;apply here|relax PR|].
 eapply use_at;[relax PA|eapply and_left;apply here|eapply and_left;eapply and_right;apply here].
Defined.
Definition successor G P e d n k E (MP:derives G (conditions P))
 (SE:derives G (source_scoped P n k E)) (HD:derives G (Le (Succ d) (base_bound P)))
 (HA:derives G (at_depth P e E d)) : derives G (at_depth P e E (Succ d)).
Proof.
 pose proof (renaming _ _ S MP) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S SE) as PS;rewrite source_scoped_rename in PS.
 pose proof (renaming _ _ S HD) as PD;cbn [rename_formula rename_term] in PD.
 pose proof (renaming _ _ S HA) as PA;rewrite at_rename in PA.
 unfold at_depth;cbn [shift_term rename_term];apply all_intro,imp_intro,imp_intro.
 eapply successor_value;[relax PM|relax PS|relax PD|relax PA|apply here].
Defined.
Definition all_bounds G P e n k E (MP:derives G (conditions P))
 (SE:derives G (source_scoped P n k E)) (HE:derives G (envelope e E)) :
 derives G (All (property P e E)).
Proof.
 apply induct;[apply property_bounded|rewrite property_inst;apply imp_intro;eapply zero;[relax MP|relax HE]|].
 pose proof (renaming _ _ S MP) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S SE) as PS;rewrite source_scoped_rename in PS.
 apply all_intro,imp_intro;rewrite property_next;apply imp_intro.
 eapply successor;[relax PM|relax PS|apply here|].
 eapply imp_elim;[apply under,here|apply forget_successor,here].
Defined.
Definition bound G P e d n k E H (MP:derives G (conditions P))
 (SE:derives G (source_scoped P n k E)) (HE:derives G (envelope e E))
 (HD:derives G (Le d (base_bound P))) (RH:derives G (represented P d E H)) : derives G (result e d H).
Proof.
 pose proof (all_elim G _ d (all_bounds G P e n k E MP SE HE)) as X;rewrite property_inst in X.
 eapply use_at;[exact (imp_elim _ _ _ X HD)|
 exact (ArithmeticWorkerEnvironmentState.representation_bound G P d E H RH)|exact RH].
Defined.
Definition polynomial_bound G P e d n k E H L (MP:derives G (conditions P))
 (SE:derives G (source_scoped P n k E)) (HE:derives G (envelope e E))
 (HD:derives G (Le d (base_bound P))) (RH:derives G (represented P d E H))
 (HL:derives G (Le (Exp d) L)) : derives G (envelope (polynomial e L) H).
Proof. eapply collapsed;[exact HL|exact (bound G P e d n k E H MP SE HE HD RH)]. Defined.
Definition from_source_depth G P e d n k E H L B W R T m l Y
 (MP:derives G (conditions P)) (SE:derives G (source_scoped P n k E))
 (HE:derives G (envelope e E)) (HD:derives G (Le d (base_bound P)))
 (RH:derives G (represented P d E H))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (SY:derives G (ArithmeticHereditaryFacts.fact T (Succ W) ArithmeticHereditaryProgram.EnvScope [m;l;Y]))
 (BY:derives G (Le Y (Exp L))) (DL:derives G (Le d l)) : derives G (envelope (polynomial e L) H).
Proof.
 eapply polynomial_bound;[exact MP|exact SE|exact HE|exact HD|exact RH|].
 exact (ArithmeticEnvironmentLength.prefix G B W R T m l Y L d MW SY BY DL).
Defined.
End ArithmeticIteratedEnvironmentCode.
Print Assumptions ArithmeticIteratedEnvironmentCode.all_bounds.
Print Assumptions ArithmeticIteratedEnvironmentCode.bound.
Print Assumptions ArithmeticIteratedEnvironmentCode.polynomial_bound.
Print Assumptions ArithmeticIteratedEnvironmentCode.from_source_depth.
