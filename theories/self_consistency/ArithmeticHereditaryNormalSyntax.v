(** One bounded joint property for normal results of accepted hereditary calls. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticHereditaryNormalSetup.
Module ArithmeticHereditaryNormalSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition normal P n t:=fact (normal_table P) (Succ (normal_bound P)) Lookup [n;t].
Lemma normal_bounded P n t : bounded (normal P n t).
Proof. apply fact_bounded. Qed.
Lemma normal_rename P n t rho : rename_formula rho (normal P n t)=
  normal (rename_parameters rho P) (rename_term rho n) (rename_term rho t).
Proof. unfold normal;cbn [rename_formula rename_term];rewrite !fact_rename;reflexivity. Qed.
Lemma normal_subst P n t sigma : subst_formula sigma (normal P n t)=
  normal (subst_parameters sigma P) (subst_term sigma n) (subst_term sigma t).
Proof. unfold normal;cbn [subst_formula subst_term];rewrite !fact_subst;reflexivity. Qed.
Definition environment P n E:=fact (entry_table P) (Succ (entry_bound P)) Context [n;E].
Lemma environment_bounded P n E : bounded (environment P n E).
Proof. apply fact_bounded. Qed.
Lemma environment_rename P n E rho : rename_formula rho (environment P n E)=
  environment (rename_parameters rho P) (rename_term rho n) (rename_term rho E).
Proof. unfold environment;cbn [rename_formula rename_term];rewrite !fact_rename;reflexivity. Qed.
Lemma environment_subst P n E sigma : subst_formula sigma (environment P n E)=
  environment (subst_parameters sigma P) (subst_term sigma n) (subst_term sigma E).
Proof. unfold environment;cbn [subst_formula subst_term];rewrite !fact_subst;reflexivity. Qed.
Definition replace_result P n E v:=Imp (environment P n E) (normal P n v).
Lemma replace_result_bounded P n E v : bounded (replace_result P n E v).
Proof. unfold replace_result;repeat first [apply fact_bounded|apply normal_bounded|apply environment_bounded|apply bounded_imp]. Qed.
Lemma replace_result_rename P n E v rho : rename_formula rho (replace_result P n E v)=
  replace_result (rename_parameters rho P) (rename_term rho n) (rename_term rho E) (rename_term rho v).
Proof. unfold replace_result;cbn [rename_formula rename_term];rewrite !normal_rename,environment_rename;reflexivity. Qed.
Lemma replace_result_subst P n E v sigma : subst_formula sigma (replace_result P n E v)=
  replace_result (subst_parameters sigma P) (subst_term sigma n) (subst_term sigma E) (subst_term sigma v).
Proof. unfold replace_result;cbn [subst_formula subst_term];rewrite !normal_subst,environment_subst;reflexivity. Qed.
Definition apply_result P n f u v:=Imp (normal P n f) (Imp (normal P n u) (normal P n v)).
Lemma apply_result_bounded P n f u v : bounded (apply_result P n f u v).
Proof. unfold apply_result;repeat first [apply fact_bounded|apply normal_bounded|apply environment_bounded|apply bounded_imp]. Qed.
Lemma apply_result_rename P n f u v rho : rename_formula rho (apply_result P n f u v)=
  apply_result (rename_parameters rho P) (rename_term rho n) (rename_term rho f) (rename_term rho u) (rename_term rho v).
Proof. unfold apply_result;cbn [rename_formula rename_term];rewrite !normal_rename;reflexivity. Qed.
Lemma apply_result_subst P n f u v sigma : subst_formula sigma (apply_result P n f u v)=
  apply_result (subst_parameters sigma P) (subst_term sigma n) (subst_term sigma f) (subst_term sigma u) (subst_term sigma v).
Proof. unfold apply_result;cbn [subst_formula subst_term];rewrite !normal_subst;reflexivity. Qed.
Definition substitute_result P m n u v:=Imp (normal P n u) (normal P (Add m n) v).
Lemma substitute_result_bounded P m n u v : bounded (substitute_result P m n u v).
Proof. unfold substitute_result;repeat first [apply fact_bounded|apply normal_bounded|apply environment_bounded|apply bounded_imp]. Qed.
Lemma substitute_result_rename P m n u v rho : rename_formula rho (substitute_result P m n u v)=
  substitute_result (rename_parameters rho P) (rename_term rho m) (rename_term rho n) (rename_term rho u) (rename_term rho v).
Proof. unfold substitute_result;cbn [rename_formula rename_term];rewrite !normal_rename;reflexivity. Qed.
Lemma substitute_result_subst P m n u v sigma : subst_formula sigma (substitute_result P m n u v)=
  substitute_result (subst_parameters sigma P) (subst_term sigma m) (subst_term sigma n) (subst_term sigma u) (subst_term sigma v).
Proof. unfold substitute_result;cbn [subst_formula subst_term];rewrite !normal_subst;reflexivity. Qed.
Definition replace_case P x r n E t v:=Imp (Eq x (query Replace [r;n;E;t;v])) (replace_result P n E v).
Definition replace_at P x:=alls 5 (worker_bound P) (replace_case (up_parameters 5 P) (up 5 x) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma replace_case_bounded P x r n E t v : bounded (replace_case P x r n E t v).
Proof. apply bounded_imp;[constructor|apply replace_result_bounded]. Qed.
Lemma replace_case_rename P x r n E t v rho : rename_formula rho (replace_case P x r n E t v)=
  replace_case (rename_parameters rho P) (rename_term rho x) (rename_term rho r) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v).
Proof. unfold replace_case,query;cbn [rename_formula];rewrite invoke_rename,replace_result_rename;reflexivity. Qed.
Lemma replace_case_subst P x r n E t v sigma : subst_formula sigma (replace_case P x r n E t v)=
  replace_case (subst_parameters sigma P) (subst_term sigma x) (subst_term sigma r) (subst_term sigma n) (subst_term sigma E) (subst_term sigma t) (subst_term sigma v).
Proof. unfold replace_case,query;cbn [subst_formula];rewrite invoke_subst,replace_result_subst;reflexivity. Qed.
Lemma replace_at_bounded P x : bounded (replace_at P x).
Proof. apply alls_bounded,replace_case_bounded. Qed.
Lemma replace_at_rename P x rho : rename_formula rho (replace_at P x)=
  replace_at (rename_parameters rho P) (rename_term rho x).
Proof. unfold replace_at;rewrite all_block_rename,replace_case_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma replace_at_subst P x sigma : subst_formula sigma (replace_at P x)=
  replace_at (subst_parameters sigma P) (subst_term sigma x).
Proof. unfold replace_at;rewrite ArithmeticUniversalBlocks.block_subst,replace_case_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition apply_case P x r n f u v:=Imp (Eq x (query Apply [r;n;f;u;v])) (apply_result P n f u v).
Definition apply_at P x:=alls 5 (worker_bound P) (apply_case (up_parameters 5 P) (up 5 x) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma apply_case_bounded P x r n f u v : bounded (apply_case P x r n f u v).
Proof. apply bounded_imp;[constructor|apply apply_result_bounded]. Qed.
Lemma apply_case_rename P x r n f u v rho : rename_formula rho (apply_case P x r n f u v)=
  apply_case (rename_parameters rho P) (rename_term rho x) (rename_term rho r) (rename_term rho n) (rename_term rho f) (rename_term rho u) (rename_term rho v).
Proof. unfold apply_case,query;cbn [rename_formula];rewrite invoke_rename,apply_result_rename;reflexivity. Qed.
Lemma apply_case_subst P x r n f u v sigma : subst_formula sigma (apply_case P x r n f u v)=
  apply_case (subst_parameters sigma P) (subst_term sigma x) (subst_term sigma r) (subst_term sigma n) (subst_term sigma f) (subst_term sigma u) (subst_term sigma v).
Proof. unfold apply_case,query;cbn [subst_formula];rewrite invoke_subst,apply_result_subst;reflexivity. Qed.
Lemma apply_at_bounded P x : bounded (apply_at P x).
Proof. apply alls_bounded,apply_case_bounded. Qed.
Lemma apply_at_rename P x rho : rename_formula rho (apply_at P x)=
  apply_at (rename_parameters rho P) (rename_term rho x).
Proof. unfold apply_at;rewrite all_block_rename,apply_case_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma apply_at_subst P x sigma : subst_formula sigma (apply_at P x)=
  apply_at (subst_parameters sigma P) (subst_term sigma x).
Proof. unfold apply_at;rewrite ArithmeticUniversalBlocks.block_subst,apply_case_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition substitute_case P x r m n t u v:=Imp (Eq x (query SubstituteForm [r;m;n;t;u;v])) (substitute_result P m n u v).
Definition substitute_at P x:=alls 6 (worker_bound P) (substitute_case (up_parameters 6 P) (up 6 x) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma substitute_case_bounded P x r m n t u v : bounded (substitute_case P x r m n t u v).
Proof. apply bounded_imp;[constructor|apply substitute_result_bounded]. Qed.
Lemma substitute_case_rename P x r m n t u v rho : rename_formula rho (substitute_case P x r m n t u v)=
  substitute_case (rename_parameters rho P) (rename_term rho x) (rename_term rho r) (rename_term rho m) (rename_term rho n) (rename_term rho t) (rename_term rho u) (rename_term rho v).
Proof. unfold substitute_case,query;cbn [rename_formula];rewrite invoke_rename,substitute_result_rename;reflexivity. Qed.
Lemma substitute_case_subst P x r m n t u v sigma : subst_formula sigma (substitute_case P x r m n t u v)=
  substitute_case (subst_parameters sigma P) (subst_term sigma x) (subst_term sigma r) (subst_term sigma m) (subst_term sigma n) (subst_term sigma t) (subst_term sigma u) (subst_term sigma v).
Proof. unfold substitute_case,query;cbn [subst_formula];rewrite invoke_subst,substitute_result_subst;reflexivity. Qed.
Lemma substitute_at_bounded P x : bounded (substitute_at P x).
Proof. apply alls_bounded,substitute_case_bounded. Qed.
Lemma substitute_at_rename P x rho : rename_formula rho (substitute_at P x)=
  substitute_at (rename_parameters rho P) (rename_term rho x).
Proof. unfold substitute_at;rewrite all_block_rename,substitute_case_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma substitute_at_subst P x sigma : subst_formula sigma (substitute_at P x)=
  substitute_at (subst_parameters sigma P) (subst_term sigma x).
Proof. unfold substitute_at;rewrite ArithmeticUniversalBlocks.block_subst,substitute_case_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition joint P x:=And (replace_at P x) (And (apply_at P x) (substitute_at P x)).
Definition property P:=joint (rename_parameters Datatypes.S P) (Var 0).
Lemma joint_bounded P x : bounded (joint P x).
Proof. apply bounded_and;[apply replace_at_bounded|apply bounded_and;[apply apply_at_bounded|apply substitute_at_bounded]]. Qed.
Lemma joint_rename P x rho : rename_formula rho (joint P x)=joint (rename_parameters rho P) (rename_term rho x).
Proof. unfold joint;cbn [rename_formula];rewrite replace_at_rename,apply_at_rename,substitute_at_rename;reflexivity. Qed.
Lemma joint_subst P x sigma : subst_formula sigma (joint P x)=joint (subst_parameters sigma P) (subst_term sigma x).
Proof. unfold joint;cbn [subst_formula];rewrite replace_at_subst,apply_at_subst,substitute_at_subst;reflexivity. Qed.
Lemma property_bounded P : bounded (property P).
Proof. apply joint_bounded. Qed.
Lemma property_inst P x : inst x (property P)=joint P x.
Proof. unfold property,inst;rewrite joint_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P rho : rename_formula (lift_rename rho) (property P)=property (rename_parameters rho P).
Proof. unfold property;rewrite joint_rename,parameters_shift;reflexivity. Qed.
End ArithmeticHereditaryNormalSyntax.
Print Assumptions ArithmeticHereditaryNormalSyntax.property_bounded.
Print Assumptions ArithmeticHereditaryNormalSyntax.property_inst.
