(** A bounded identity invariant for replacement and atomic application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticBinaryConstructors ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticHereditaryIdentitySetup.
Module ArithmeticHereditaryIdentitySyntax.
Import ListNotations StructuralCodes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticHereditaryIdentitySetup.ArithmeticHereditaryIdentitySetup.
Definition normal P n t:=fact (normal_table P) (Succ (normal_bound P)) Lookup [n;t].
Lemma normal_bounded P n t : bounded (normal P n t).
Proof. apply fact_bounded. Qed.
Lemma normal_rename P n t rho : rename_formula rho (normal P n t)=
  normal (rename_parameters rho P) (rename_term rho n) (rename_term rho t).
Proof. unfold normal;rewrite fact_rename;reflexivity. Qed.
Lemma normal_subst P n t sigma : subst_formula sigma (normal P n t)=
  normal (subst_parameters sigma P) (subst_term sigma n) (subst_term sigma t).
Proof. unfold normal;rewrite fact_subst;reflexivity. Qed.
Definition atomic P n t:=fact (normal_table P) (Succ (normal_bound P)) Maximum [n;t].
Lemma atomic_bounded P n t : bounded (atomic P n t).
Proof. apply fact_bounded. Qed.
Lemma atomic_rename P n t rho : rename_formula rho (atomic P n t)=
  atomic (rename_parameters rho P) (rename_term rho n) (rename_term rho t).
Proof. unfold atomic;rewrite fact_rename;reflexivity. Qed.
Lemma atomic_subst P n t sigma : subst_formula sigma (atomic P n t)=
  atomic (subst_parameters sigma P) (subst_term sigma n) (subst_term sigma t).
Proof. unfold atomic;rewrite fact_subst;reflexivity. Qed.
Definition variables P E:=fact (entry_table P) (Succ (entry_bound P)) Context [Zero;E].
Lemma variables_bounded P E : bounded (variables P E).
Proof. apply fact_bounded. Qed.
Lemma variables_rename P E rho : rename_formula rho (variables P E)=
  variables (rename_parameters rho P) (rename_term rho E).
Proof. unfold variables;rewrite fact_rename;reflexivity. Qed.
Lemma variables_subst P E sigma : subst_formula sigma (variables P E)=
  variables (subst_parameters sigma P) (subst_term sigma E).
Proof. unfold variables;rewrite fact_subst;reflexivity. Qed.
Definition replace_result P (r:term) n E t v:=Imp (normal P n t) (Imp (variables P E) (Eq v t)).
Lemma replace_result_bounded P r n E t v : bounded (replace_result P r n E t v).
Proof. apply bounded_imp;[apply normal_bounded|apply bounded_imp;[apply variables_bounded|constructor]]. Qed.
Definition apply_result P (r:term) n f u v:=Imp (atomic P n f) (Eq v (binary TApp f u)).
Lemma apply_result_bounded P r n f u v : bounded (apply_result P r n f u v).
Proof. apply bounded_imp;[apply atomic_bounded|constructor]. Qed.
Lemma replace_result_rename P r n E t v rho : rename_formula rho (replace_result P r n E t v)=
  replace_result (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v).
Proof. unfold replace_result;cbn [rename_formula];rewrite normal_rename,variables_rename;reflexivity. Qed.
Lemma replace_result_subst P r n E t v sigma : subst_formula sigma (replace_result P r n E t v)=
  replace_result (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma n) (subst_term sigma E) (subst_term sigma t) (subst_term sigma v).
Proof. unfold replace_result;cbn [subst_formula];rewrite normal_subst,variables_subst;reflexivity. Qed.
Lemma apply_result_rename P r n f u v rho : rename_formula rho (apply_result P r n f u v)=
  apply_result (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho f) (rename_term rho u) (rename_term rho v).
Proof. unfold apply_result;cbn [rename_formula];rewrite atomic_rename,binary_rename;reflexivity. Qed.
Lemma apply_result_subst P r n f u v sigma : subst_formula sigma (apply_result P r n f u v)=
  apply_result (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma n) (subst_term sigma f) (subst_term sigma u) (subst_term sigma v).
Proof. unfold apply_result;cbn [subst_formula];rewrite atomic_subst;reflexivity. Qed.
Definition replace_case P x r n E t v:=Imp (Eq x (query Replace [r;n;E;t;v])) (replace_result P r n E t v).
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
Definition apply_case P x r n f u v:=Imp (Eq x (query Apply [r;n;f;u;v])) (apply_result P r n f u v).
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
Definition joint P x:=And (replace_at P x) (apply_at P x).
Definition property P:=joint (rename_parameters Datatypes.S P) (Var 0).
Lemma joint_bounded P x : bounded (joint P x).
Proof. apply bounded_and;[apply replace_at_bounded|apply apply_at_bounded]. Qed.
Lemma joint_rename P x rho : rename_formula rho (joint P x)=joint (rename_parameters rho P) (rename_term rho x).
Proof. unfold joint;cbn [rename_formula];rewrite replace_at_rename,apply_at_rename;reflexivity. Qed.
Lemma joint_subst P x sigma : subst_formula sigma (joint P x)=joint (subst_parameters sigma P) (subst_term sigma x).
Proof. unfold joint;cbn [subst_formula];rewrite replace_at_subst,apply_at_subst;reflexivity. Qed.
Lemma property_bounded P : bounded (property P).
Proof. apply joint_bounded. Qed.
Lemma property_inst P x : inst x (property P)=joint P x.
Proof. unfold property,inst;rewrite joint_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P rho : rename_formula (lift_rename rho) (property P)=property (rename_parameters rho P).
Proof. unfold property;rewrite joint_rename,parameters_shift;reflexivity. Qed.
End ArithmeticHereditaryIdentitySyntax.
Print Assumptions ArithmeticHereditaryIdentitySyntax.property_bounded.
Print Assumptions ArithmeticHereditaryIdentitySyntax.property_inst.
