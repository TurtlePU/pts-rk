(** Bounded next-model witnesses with the actual full lifted environment.
    Temporary transport models are eliminated; only the four next models
    and the small shift witness are retained. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticTypedLiftModelActions ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticFiniteSetActions ArithmeticJointWorkerData
 ArithmeticBoundedWorkerLimitActions ArithmeticBoundedWorkerModelSyntax ArithmeticJointWorkerDataGuards ArithmeticJointWorkerHelperModels ArithmeticJointWorkerHelpers
 ArithmeticSupportedLiftInstances ArithmeticSupportedLiftActions ArithmeticSupportedLiftResult.
Module ArithmeticSupportedLiftModelResult.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticWitnessAssignments.ArithmeticWitnessAssignments.
Definition storage N L C:=ArithmeticJointWorkerHelperModels.storage N L (ArithmeticJointWorkerData.next_data N L C).
Lemma storage_rename N L C f : rename_term f (storage N L C)=storage (ArithmeticHereditaryNormalSetup.rename_parameters f N) (rename_term f L) (rename_term f C).
Proof. unfold storage,ArithmeticJointWorkerHelperModels.storage,ArithmeticJointWorkerHelperModels.model_limit;rewrite ArithmeticJointWorkerHelperModels.capacity_rename,ArithmeticJointWorkerHelperModels.successor_rename,!ArithmeticBoundedWorkerLimitActions.plus_rename, ArithmeticJointWorkerHelperModels.syntax_rename,ArithmeticJointWorkerHelperModels.normal_rename,ArithmeticJointWorkerHelperModels.entry_rename,!ArithmeticJointWorkerDataGuards.next_data_rename;reflexivity. Qed.
Lemma storage_subst N L C f : subst_term f (storage N L C)=storage (ArithmeticHereditaryNormalSetup.subst_parameters f N) (subst_term f L) (subst_term f C).
Proof. unfold storage,ArithmeticJointWorkerHelperModels.storage,ArithmeticJointWorkerHelperModels.model_limit;rewrite ArithmeticBoundedWorkerModelSyntax.capacity_subst,ArithmeticBoundedWorkerLimitActions.successor_subst,!ArithmeticBoundedWorkerLimitActions.plus_subst, ArithmeticSupportedLiftActions.helper_syntax_subst,ArithmeticSupportedLiftActions.helper_normal_subst,ArithmeticSupportedLiftActions.helper_entry_subst,!ArithmeticJointWorkerDataGuards.next_data_subst;reflexivity. Qed.
Section Mode.
Variable retained:bool.
Definition point_for S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek:=And (ArithmeticHereditaryNormalSetup.conditions (ArithmeticSupportedLiftInstances.output N L C (fun j=>match j with 0=>Rk|1=>Nk|2=>Tk|_=>Ek end)))
 ((ArithmeticSupportedLiftResult.result_for retained) S P Q (ArithmeticSupportedLiftInstances.output N L C (fun j=>match j with 0=>Rk|1=>Nk|2=>Tk|_=>Ek end)) (ArithmeticJointWorkerData.next_data N L C) r m Cb n Db d k E l F A T Z).
Lemma point_bounded_for S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek : bounded (point_for S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek).
Proof. apply bounded_and;[apply ArithmeticTypedLiftModelActions.normal_conditions_bounded|apply (ArithmeticSupportedLiftResult.result_bounded_for retained)]. Qed.
Lemma point_rename_for S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek f : rename_formula f (point_for S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek)=point_for (ArithmeticHereditaryNormalSetup.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (ArithmeticHereditaryNormalSetup.rename_parameters f N) (rename_term f L) (rename_term f C) (rename_term f r) (rename_term f m) (rename_term f Cb) (rename_term f n) (rename_term f Db) (rename_term f d) (rename_term f k) (rename_term f E) (rename_term f l) (rename_term f F) (rename_term f A) (rename_term f T) (rename_term f Z) (rename_term f Rk) (rename_term f Nk) (rename_term f Tk) (rename_term f Ek).
Proof. unfold point_for;cbn [rename_formula];rewrite ArithmeticHereditaryNormalSetup.conditions_rename,(ArithmeticSupportedLiftResult.result_rename_for retained),!ArithmeticSupportedLiftActions.output_rename,ArithmeticJointWorkerDataGuards.next_data_rename;reflexivity. Qed.
Lemma point_subst_for S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek f : subst_formula f (point_for S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek)=point_for (ArithmeticHereditaryNormalSetup.subst_parameters f S) (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q) (ArithmeticHereditaryNormalSetup.subst_parameters f N) (subst_term f L) (subst_term f C) (subst_term f r) (subst_term f m) (subst_term f Cb) (subst_term f n) (subst_term f Db) (subst_term f d) (subst_term f k) (subst_term f E) (subst_term f l) (subst_term f F) (subst_term f A) (subst_term f T) (subst_term f Z) (subst_term f Rk) (subst_term f Nk) (subst_term f Tk) (subst_term f Ek).
Proof. unfold point_for;cbn [subst_formula];rewrite ArithmeticTypedLiftModelActions.normal_conditions_subst,(ArithmeticSupportedLiftResult.result_subst_for retained),!ArithmeticSupportedLiftActions.output_subst,ArithmeticJointWorkerDataGuards.next_data_subst;reflexivity. Qed.
Definition package_for S P Q N L C r m Cb n Db d k E l F A T Z:=exists_block 4 (storage N L C) (point_for (ArithmeticHereditaryNormalSetup.up_parameters 4 S) (ArithmeticTypingOffsetParameters.up_parameters 4 P) (ArithmeticTypingOffsetParameters.up_parameters 4 Q) (ArithmeticHereditaryNormalSetup.up_parameters 4 N) (up 4 L) (up 4 C) (up 4 r) (up 4 m) (up 4 Cb) (up 4 n) (up 4 Db) (up 4 d) (up 4 k) (up 4 E) (up 4 l) (up 4 F) (up 4 A) (up 4 T) (up 4 Z) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma package_bounded_for S P Q N L C r m Cb n Db d k E l F A T Z : bounded (package_for S P Q N L C r m Cb n Db d k E l F A T Z).
Proof. apply exists_bounded,point_bounded_for. Qed.
Lemma package_rename_for S P Q N L C r m Cb n Db d k E l F A T Z f : rename_formula f (package_for S P Q N L C r m Cb n Db d k E l F A T Z)=package_for (ArithmeticHereditaryNormalSetup.rename_parameters f S) (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q) (ArithmeticHereditaryNormalSetup.rename_parameters f N) (rename_term f L) (rename_term f C) (rename_term f r) (rename_term f m) (rename_term f Cb) (rename_term f n) (rename_term f Db) (rename_term f d) (rename_term f k) (rename_term f E) (rename_term f l) (rename_term f F) (rename_term f A) (rename_term f T) (rename_term f Z).
Proof. unfold package_for;rewrite block_rename,point_rename_for,storage_rename,!ArithmeticHereditaryNormalSetup.up_parameters_rename,!ArithmeticTypingOffsetParameters.up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition introduce_for G S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek
 (BRk:derives G (Le Rk (storage N L C)))
 (BNk:derives G (Le Nk (storage N L C)))
 (BTk:derives G (Le Tk (storage N L C)))
 (BEk:derives G (Le Ek (storage N L C)))
 (HP:derives G (point_for S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek)) : derives G (package_for S P Q N L C r m Cb n Db d k E l F A T Z).
Proof.
 unfold package_for;eapply (ArithmeticWitnessAssignments.witnesses _ 4 _ _ (fun j=>match j with 0=>Ek|1=>Tk|2=>Nk|_=>Rk end)).
 - intros [|[|[|[|j]]]] HJ;try lia;assumption.
 - rewrite point_subst_for,!ArithmeticHereditaryNormalSetup.parameters_assign,!ArithmeticTypingOffsetParameters.parameters_assign,!assign_up;cbn [subst_term];exact HP.
Defined.
End Mode.
Definition point S P Q N L C r m Cb n Db d k E l F A T Z Rk Nk Tk Ek:=And (ArithmeticHereditaryNormalSetup.conditions (ArithmeticSupportedLiftInstances.output N L C (fun j=>match j with 0=>Rk|1=>Nk|2=>Tk|_=>Ek end)))
 (ArithmeticSupportedLiftResult.result S P Q (ArithmeticSupportedLiftInstances.output N L C (fun j=>match j with 0=>Rk|1=>Nk|2=>Tk|_=>Ek end)) (ArithmeticJointWorkerData.next_data N L C) r m Cb n Db d k E l F A T Z).
Definition point_bounded := point_bounded_for false.
Definition point_rename := point_rename_for false.
Definition point_subst := point_subst_for false.
Definition package S P Q N L C r m Cb n Db d k E l F A T Z:=exists_block 4 (storage N L C) (point (ArithmeticHereditaryNormalSetup.up_parameters 4 S) (ArithmeticTypingOffsetParameters.up_parameters 4 P) (ArithmeticTypingOffsetParameters.up_parameters 4 Q) (ArithmeticHereditaryNormalSetup.up_parameters 4 N) (up 4 L) (up 4 C) (up 4 r) (up 4 m) (up 4 Cb) (up 4 n) (up 4 Db) (up 4 d) (up 4 k) (up 4 E) (up 4 l) (up 4 F) (up 4 A) (up 4 T) (up 4 Z) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition package_bounded := package_bounded_for false.
Definition package_rename := package_rename_for false.
Definition introduce := introduce_for false.
End ArithmeticSupportedLiftModelResult.
Print Assumptions ArithmeticSupportedLiftModelResult.package_bounded.
Print Assumptions ArithmeticSupportedLiftModelResult.introduce.
