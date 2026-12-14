(** A joint bounded invariant for mapped/aligned replacement, application,
    and substitution at zero. Output bounds come from the original worker facts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticHereditaryNaturalitySetup.
Module ArithmeticHereditaryNaturalitySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Definition mapped_point P r n E t v k F w:=Imp (Le k n) (Imp (mapped P k E F) (Imp (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;t;w]) (shifted P k v w))).
Lemma mapped_point_bounded P r n E t v k F w : bounded (mapped_point P r n E t v k F w).
Proof. unfold mapped_point;repeat first [apply bounded_imp|apply fact_bounded|apply mapped_bounded|apply aligned_bounded|apply shifted_bounded|constructor]. Qed.
Lemma mapped_point_rename P r n E t v k F w rho : rename_formula rho (mapped_point P r n E t v k F w)=
 mapped_point (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v) (rename_term rho k) (rename_term rho F) (rename_term rho w).
Proof. unfold mapped_point;cbn [rename_formula rename_term];rewrite !mapped_rename,!fact_rename,!shifted_rename;reflexivity. Qed.
Lemma mapped_point_subst P r n E t v k F w sigma : subst_formula sigma (mapped_point P r n E t v k F w)=
 mapped_point (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma n) (subst_term sigma E) (subst_term sigma t) (subst_term sigma v) (subst_term sigma k) (subst_term sigma F) (subst_term sigma w).
Proof. unfold mapped_point;cbn [subst_formula subst_term];rewrite !mapped_subst,!fact_subst,!shifted_subst;reflexivity. Qed.
Definition mapped_range P r n E t v:=alls 3 (worker_bound P) (mapped_point (up_parameters 3 P) (up 3 r) (up 3 n) (up 3 E) (up 3 t) (up 3 v) (Var 2) (Var 1) (Var 0)).
Lemma mapped_range_bounded P r n E t v : bounded (mapped_range P r n E t v).
Proof. apply alls_bounded,mapped_point_bounded. Qed.
Lemma mapped_range_rename P r n E t v rho : rename_formula rho (mapped_range P r n E t v)=
 mapped_range (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v).
Proof. unfold mapped_range;rewrite all_block_rename,mapped_point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma mapped_range_subst P r n E t v sigma : subst_formula sigma (mapped_range P r n E t v)=
 mapped_range (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma n) (subst_term sigma E) (subst_term sigma t) (subst_term sigma v).
Proof. unfold mapped_range;rewrite ArithmeticUniversalBlocks.block_subst,mapped_point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition aligned_point P r n E t v k F s w:=Imp (Le k n) (Imp (aligned P (Succ k) k E F) (Imp (shifted P (Succ k) t s) (Imp (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;Succ n;F;s;w]) (shifted P k v w)))).
Lemma aligned_point_bounded P r n E t v k F s w : bounded (aligned_point P r n E t v k F s w).
Proof. unfold aligned_point;repeat first [apply bounded_imp|apply fact_bounded|apply mapped_bounded|apply aligned_bounded|apply shifted_bounded|constructor]. Qed.
Lemma aligned_point_rename P r n E t v k F s w rho : rename_formula rho (aligned_point P r n E t v k F s w)=
 aligned_point (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v) (rename_term rho k) (rename_term rho F) (rename_term rho s) (rename_term rho w).
Proof. unfold aligned_point;cbn [rename_formula rename_term];rewrite !aligned_rename,!shifted_rename,!fact_rename;reflexivity. Qed.
Lemma aligned_point_subst P r n E t v k F s w sigma : subst_formula sigma (aligned_point P r n E t v k F s w)=
 aligned_point (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma n) (subst_term sigma E) (subst_term sigma t) (subst_term sigma v) (subst_term sigma k) (subst_term sigma F) (subst_term sigma s) (subst_term sigma w).
Proof. unfold aligned_point;cbn [subst_formula subst_term];rewrite !aligned_subst,!shifted_subst,!fact_subst;reflexivity. Qed.
Definition aligned_range P r n E t v:=alls 4 (worker_bound P) (aligned_point (up_parameters 4 P) (up 4 r) (up 4 n) (up 4 E) (up 4 t) (up 4 v) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma aligned_range_bounded P r n E t v : bounded (aligned_range P r n E t v).
Proof. apply alls_bounded,aligned_point_bounded. Qed.
Lemma aligned_range_rename P r n E t v rho : rename_formula rho (aligned_range P r n E t v)=
 aligned_range (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v).
Proof. unfold aligned_range;rewrite all_block_rename,aligned_point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma aligned_range_subst P r n E t v sigma : subst_formula sigma (aligned_range P r n E t v)=
 aligned_range (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma n) (subst_term sigma E) (subst_term sigma t) (subst_term sigma v).
Proof. unfold aligned_range;rewrite ArithmeticUniversalBlocks.block_subst,aligned_point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition apply_point P r n f u v k g z w:=Imp (Le k n) (Imp (shifted P k f g) (Imp (shifted P k u z) (Imp (fact (worker_table P) (Succ (worker_bound P)) (slot Apply) [r;Succ n;g;z;w]) (shifted P k v w)))).
Lemma apply_point_bounded P r n f u v k g z w : bounded (apply_point P r n f u v k g z w).
Proof. unfold apply_point;repeat first [apply bounded_imp|apply fact_bounded|apply mapped_bounded|apply aligned_bounded|apply shifted_bounded|constructor]. Qed.
Lemma apply_point_rename P r n f u v k g z w rho : rename_formula rho (apply_point P r n f u v k g z w)=
 apply_point (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho f) (rename_term rho u) (rename_term rho v) (rename_term rho k) (rename_term rho g) (rename_term rho z) (rename_term rho w).
Proof. unfold apply_point;cbn [rename_formula rename_term];rewrite !shifted_rename,!fact_rename;reflexivity. Qed.
Lemma apply_point_subst P r n f u v k g z w sigma : subst_formula sigma (apply_point P r n f u v k g z w)=
 apply_point (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma n) (subst_term sigma f) (subst_term sigma u) (subst_term sigma v) (subst_term sigma k) (subst_term sigma g) (subst_term sigma z) (subst_term sigma w).
Proof. unfold apply_point;cbn [subst_formula subst_term];rewrite !shifted_subst,!fact_subst;reflexivity. Qed.
Definition apply_range P r n f u v:=alls 4 (worker_bound P) (apply_point (up_parameters 4 P) (up 4 r) (up 4 n) (up 4 f) (up 4 u) (up 4 v) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma apply_range_bounded P r n f u v : bounded (apply_range P r n f u v).
Proof. apply alls_bounded,apply_point_bounded. Qed.
Lemma apply_range_rename P r n f u v rho : rename_formula rho (apply_range P r n f u v)=
 apply_range (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho f) (rename_term rho u) (rename_term rho v).
Proof. unfold apply_range;rewrite all_block_rename,apply_point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma apply_range_subst P r n f u v sigma : subst_formula sigma (apply_range P r n f u v)=
 apply_range (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma n) (subst_term sigma f) (subst_term sigma u) (subst_term sigma v).
Proof. unfold apply_range;rewrite ArithmeticUniversalBlocks.block_subst,apply_point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition substitute_point P r m n t u v k s z w:=Imp (Eq m Zero) (Imp (Le k n) (Imp (shifted P (Succ k) t s) (Imp (shifted P k u z) (Imp (fact (worker_table P) (Succ (worker_bound P)) (slot SubstituteForm) [r;Zero;Succ n;s;z;w]) (shifted P k v w))))).
Lemma substitute_point_bounded P r m n t u v k s z w : bounded (substitute_point P r m n t u v k s z w).
Proof. unfold substitute_point;repeat first [apply bounded_imp|apply fact_bounded|apply mapped_bounded|apply aligned_bounded|apply shifted_bounded|constructor]. Qed.
Lemma substitute_point_rename P r m n t u v k s z w rho : rename_formula rho (substitute_point P r m n t u v k s z w)=
 substitute_point (rename_parameters rho P) (rename_term rho r) (rename_term rho m) (rename_term rho n) (rename_term rho t) (rename_term rho u) (rename_term rho v) (rename_term rho k) (rename_term rho s) (rename_term rho z) (rename_term rho w).
Proof. unfold substitute_point;cbn [rename_formula rename_term];rewrite !shifted_rename,!fact_rename;reflexivity. Qed.
Lemma substitute_point_subst P r m n t u v k s z w sigma : subst_formula sigma (substitute_point P r m n t u v k s z w)=
 substitute_point (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma m) (subst_term sigma n) (subst_term sigma t) (subst_term sigma u) (subst_term sigma v) (subst_term sigma k) (subst_term sigma s) (subst_term sigma z) (subst_term sigma w).
Proof. unfold substitute_point;cbn [subst_formula subst_term];rewrite !shifted_subst,!fact_subst;reflexivity. Qed.
Definition substitute_range P r m n t u v:=alls 4 (worker_bound P) (substitute_point (up_parameters 4 P) (up 4 r) (up 4 m) (up 4 n) (up 4 t) (up 4 u) (up 4 v) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma substitute_range_bounded P r m n t u v : bounded (substitute_range P r m n t u v).
Proof. apply alls_bounded,substitute_point_bounded. Qed.
Lemma substitute_range_rename P r m n t u v rho : rename_formula rho (substitute_range P r m n t u v)=
 substitute_range (rename_parameters rho P) (rename_term rho r) (rename_term rho m) (rename_term rho n) (rename_term rho t) (rename_term rho u) (rename_term rho v).
Proof. unfold substitute_range;rewrite all_block_rename,substitute_point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma substitute_range_subst P r m n t u v sigma : subst_formula sigma (substitute_range P r m n t u v)=
 substitute_range (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma m) (subst_term sigma n) (subst_term sigma t) (subst_term sigma u) (subst_term sigma v).
Proof. unfold substitute_range;rewrite ArithmeticUniversalBlocks.block_subst,substitute_point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition replace_result P r n E t v:=Imp (Le v (worker_bound P)) (And (mapped_range P r n E t v) (aligned_range P r n E t v)).
Lemma replace_result_bounded P r n E t v : bounded (replace_result P r n E t v).
Proof. apply bounded_imp;[constructor|];apply bounded_and;[apply mapped_range_bounded|apply aligned_range_bounded]. Qed.
Lemma replace_result_rename P r n E t v rho : rename_formula rho (replace_result P r n E t v)=
 replace_result (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v).
Proof. unfold replace_result;cbn [rename_formula];rewrite mapped_range_rename,aligned_range_rename;reflexivity. Qed.
Lemma replace_result_subst P r n E t v sigma : subst_formula sigma (replace_result P r n E t v)=
 replace_result (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma n) (subst_term sigma E) (subst_term sigma t) (subst_term sigma v).
Proof. unfold replace_result;cbn [subst_formula];rewrite mapped_range_subst,aligned_range_subst;reflexivity. Qed.
Definition apply_result P r n f u v:=Imp (Le v (worker_bound P)) (apply_range P r n f u v).
Lemma apply_result_bounded P r n f u v : bounded (apply_result P r n f u v).
Proof. apply bounded_imp;[constructor|];apply apply_range_bounded. Qed.
Lemma apply_result_rename P r n f u v rho : rename_formula rho (apply_result P r n f u v)=
 apply_result (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho f) (rename_term rho u) (rename_term rho v).
Proof. unfold apply_result;cbn [rename_formula];rewrite apply_range_rename;reflexivity. Qed.
Lemma apply_result_subst P r n f u v sigma : subst_formula sigma (apply_result P r n f u v)=
 apply_result (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma n) (subst_term sigma f) (subst_term sigma u) (subst_term sigma v).
Proof. unfold apply_result;cbn [subst_formula];rewrite apply_range_subst;reflexivity. Qed.
Definition substitute_result P r m n t u v:=Imp (Le v (worker_bound P)) (substitute_range P r m n t u v).
Lemma substitute_result_bounded P r m n t u v : bounded (substitute_result P r m n t u v).
Proof. apply bounded_imp;[constructor|];apply substitute_range_bounded. Qed.
Lemma substitute_result_rename P r m n t u v rho : rename_formula rho (substitute_result P r m n t u v)=
 substitute_result (rename_parameters rho P) (rename_term rho r) (rename_term rho m) (rename_term rho n) (rename_term rho t) (rename_term rho u) (rename_term rho v).
Proof. unfold substitute_result;cbn [rename_formula];rewrite substitute_range_rename;reflexivity. Qed.
Lemma substitute_result_subst P r m n t u v sigma : subst_formula sigma (substitute_result P r m n t u v)=
 substitute_result (subst_parameters sigma P) (subst_term sigma r) (subst_term sigma m) (subst_term sigma n) (subst_term sigma t) (subst_term sigma u) (subst_term sigma v).
Proof. unfold substitute_result;cbn [subst_formula];rewrite substitute_range_subst;reflexivity. Qed.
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
Definition substitute_case P x r m n t u v:=Imp (Eq x (query SubstituteForm [r;m;n;t;u;v])) (substitute_result P r m n t u v).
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
End ArithmeticHereditaryNaturalitySyntax.
Print Assumptions ArithmeticHereditaryNaturalitySyntax.property_bounded.
Print Assumptions ArithmeticHereditaryNaturalitySyntax.property_inst.
