(** An actual shifted environment and complete support in the next worker
    model. The transient worker-transport tables are not part of the result. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticDigitSubstitution ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticBoundedWorkerLimitActions ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypingOffsetParameters ArithmeticLiftedEnvironmentSyntax ArithmeticSupportedEnvironmentSyntax.
Module ArithmeticSupportedLiftResult.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition shifted K Z Y:=fact (ArithmeticHereditaryNormalSetup.worker_table K)
 (Succ (ArithmeticHereditaryNormalSetup.worker_bound K)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [Z;Y].
Lemma shifted_rename K Z Y f : rename_formula f (shifted K Z Y)=shifted
 (ArithmeticHereditaryNormalSetup.rename_parameters f K) (rename_term f Z) (rename_term f Y).
Proof. unfold shifted;rewrite fact_rename;reflexivity. Qed.
Lemma shifted_subst K Z Y f : subst_formula f (shifted K Z Y)=shifted
 (ArithmeticHereditaryNormalSetup.subst_parameters f K) (subst_term f Z) (subst_term f Y).
Proof. unfold shifted;rewrite fact_subst;reflexivity. Qed.
Section Mode.
Variable retained:bool.
Definition point_for S P Q K U r m C n D d k E l F A T Z Y:=And (shifted K Z Y)
 ((ArithmeticSupportedEnvironmentSyntax.environment_for retained) S P Q K U r m C n D (Succ d)
 (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Definition result_for S P Q K U r m C n D d k E l F A T Z:=BEx U (point_for (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S S) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q) (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S K) (shift_term U) (shift_term r) (shift_term m) (shift_term C) (shift_term n) (shift_term D) (shift_term d) (shift_term k) (shift_term E) (shift_term l) (shift_term F) (shift_term A) (shift_term T) (shift_term Z) (Var 0)).
Lemma point_bounded_for S P Q K U r m C n D d k E l F A T Z Y : bounded (point_for S P Q K U r m C n D d k E l F A T Z Y).
Proof. apply bounded_and;[apply fact_bounded|apply (ArithmeticSupportedEnvironmentSyntax.environment_bounded_for retained)]. Qed.
Lemma result_bounded_for S P Q K U r m C n D d k E l F A T Z : bounded (result_for S P Q K U r m C n D d k E l F A T Z).
Proof. apply bounded_ex,point_bounded_for. Qed.
Lemma point_rename_for S P Q K U r m C n D d k E l F A T Z Y f : rename_formula f (point_for S P Q K U r m C n D d k E l F A T Z Y)=
 point_for (ArithmeticHereditaryNormalSetup.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (ArithmeticHereditaryNormalSetup.rename_parameters f K) (rename_term f U) (rename_term f r) (rename_term f m) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f d) (rename_term f k) (rename_term f E) (rename_term f l) (rename_term f F) (rename_term f A) (rename_term f T) (rename_term f Z) (rename_term f Y).
Proof. unfold point_for;cbn [rename_formula];rewrite shifted_rename,(ArithmeticSupportedEnvironmentSyntax.environment_rename_for retained);
 cbn [rename_term];rewrite !ArithmeticBoundedWorkerLimitActions.binary_rename,ArithmeticLiftedEnvironmentSyntax.lifted_rename;reflexivity. Qed.
Lemma point_subst_for S P Q K U r m C n D d k E l F A T Z Y f : subst_formula f (point_for S P Q K U r m C n D d k E l F A T Z Y)=
 point_for (ArithmeticHereditaryNormalSetup.subst_parameters f S) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (ArithmeticHereditaryNormalSetup.subst_parameters f K) (subst_term f U) (subst_term f r) (subst_term f m) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f d) (subst_term f k) (subst_term f E) (subst_term f l) (subst_term f F) (subst_term f A) (subst_term f T) (subst_term f Z) (subst_term f Y).
Proof. unfold point_for;cbn [subst_formula];rewrite shifted_subst,(ArithmeticSupportedEnvironmentSyntax.environment_subst_for retained);
 cbn [subst_term];rewrite !ArithmeticBoundedWorkerLimitActions.binary_subst,ArithmeticLiftedEnvironmentSyntax.lifted_subst;reflexivity. Qed.
Lemma result_rename_for S P Q K U r m C n D d k E l F A T Z f : rename_formula f (result_for S P Q K U r m C n D d k E l F A T Z)=
 result_for (ArithmeticHereditaryNormalSetup.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (ArithmeticHereditaryNormalSetup.rename_parameters f K) (rename_term f U) (rename_term f r) (rename_term f m) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f d) (rename_term f k) (rename_term f E) (rename_term f l) (rename_term f F) (rename_term f A) (rename_term f T) (rename_term f Z).
Proof. unfold result_for,BEx;cbn [rename_formula rename_term];rewrite point_rename_for,
 !ArithmeticHereditaryNormalSetup.parameters_shift,!ArithmeticTypingOffsetParameters.parameters_shift,!rename_shift;reflexivity. Qed.
Lemma normal_parameters_lift P f : ArithmeticHereditaryNormalSetup.subst_parameters (lift_subst f) (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S P)=ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S (ArithmeticHereditaryNormalSetup.subst_parameters f P).
Proof. exact (ArithmeticHereditaryNormalSetup.up_parameters_subst 1 P f). Qed.
Lemma typing_parameters_lift P f : ArithmeticTypingOffsetParameters.subst_parameters (lift_subst f) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P)=ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S (ArithmeticTypingOffsetParameters.subst_parameters f P).
Proof. exact (ArithmeticTypingOffsetParameters.up_parameters_subst 1 P f). Qed.
Lemma result_subst_for S P Q K U r m C n D d k E l F A T Z f : subst_formula f (result_for S P Q K U r m C n D d k E l F A T Z)=
 result_for (ArithmeticHereditaryNormalSetup.subst_parameters f S) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (ArithmeticHereditaryNormalSetup.subst_parameters f K) (subst_term f U) (subst_term f r) (subst_term f m) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f d) (subst_term f k) (subst_term f E) (subst_term f l) (subst_term f F) (subst_term f A) (subst_term f T) (subst_term f Z).
Proof. unfold result_for,BEx;cbn [subst_formula subst_term];rewrite point_subst_for,
 !normal_parameters_lift,!typing_parameters_lift,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Definition introduce_for G S P Q K U r m C n D d k E l F A T Z Y (BY:derives G (Le Y U))
 (HP:derives G (point_for S P Q K U r m C n D d k E l F A T Z Y)) : derives G (result_for S P Q K U r m C n D d k E l F A T Z).
Proof.
 apply (ex_intro _ _ Y);cbn [inst subst_formula subst_term replace_zero];rewrite point_subst_for,
 !ArithmeticHereditaryNormalSetup.parameters_inst,!ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term;
 cbn [subst_term replace_zero];apply and_intro;assumption.
Defined.
End Mode.
Definition point S P Q K U r m C n D d k E l F A T Z Y:=And (shifted K Z Y)
 (ArithmeticSupportedEnvironmentSyntax.environment S P Q K U r m C n D (Succ d)
 (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Definition result S P Q K U r m C n D d k E l F A T Z:=BEx U (point (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S S) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q) (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S K) (shift_term U) (shift_term r) (shift_term m) (shift_term C) (shift_term n) (shift_term D) (shift_term d) (shift_term k) (shift_term E) (shift_term l) (shift_term F) (shift_term A) (shift_term T) (shift_term Z) (Var 0)).
Definition point_bounded := point_bounded_for false.
Definition result_bounded := result_bounded_for false.
Definition point_rename := point_rename_for false.
Definition point_subst := point_subst_for false.
Definition result_rename := result_rename_for false.
Definition result_subst := result_subst_for false.
Definition introduce := introduce_for false.
End ArithmeticSupportedLiftResult.
Print Assumptions ArithmeticSupportedLiftResult.result_bounded.
Print Assumptions ArithmeticSupportedLiftResult.introduce.
