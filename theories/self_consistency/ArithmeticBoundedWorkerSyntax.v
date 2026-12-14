(** Bounded joint construction property on the SMALL source-worker graph.
    Destination computations occur only as existential conclusions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNaturalitySetup ArithmeticWorkerConstructionMode ArithmeticIteratedEnvironmentSetup ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportResults ArithmeticWorkerRootState ArithmeticBoundedWorkerSetup.
Module ArithmeticBoundedWorkerSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticWorkerConstructionMode.ArithmeticWorkerConstructionMode ArithmeticBoundedWorkerSetup.ArithmeticBoundedWorkerSetup.
Definition worker_bound P:=ArithmeticHereditaryNormalSetup.worker_bound (source P).
Lemma worker_bound_rename P rho : rename_term rho (worker_bound P)=worker_bound (rename_parameters rho P).
Proof. reflexivity. Qed.
Lemma worker_bound_subst P rho : subst_term rho (worker_bound P)=worker_bound (subst_parameters rho P).
Proof. reflexivity. Qed.
Definition worker_table P:=ArithmeticHereditaryNormalSetup.worker_table (source P).
Lemma worker_table_rename P rho : rename_term rho (worker_table P)=worker_table (rename_parameters rho P).
Proof. reflexivity. Qed.
Lemma worker_table_subst P rho : subst_term rho (worker_table P)=worker_table (subst_parameters rho P).
Proof. reflexivity. Qed.
Definition range_bound P:=ArithmeticHereditaryNaturalitySetup.worker_bound (transport P).
Lemma range_bound_rename P rho : rename_term rho (range_bound P)=range_bound (rename_parameters rho P).
Proof. reflexivity. Qed.
Lemma range_bound_subst P rho : subst_term rho (range_bound P)=range_bound (subst_parameters rho P).
Proof. reflexivity. Qed.
Definition normal P n t:=ArithmeticHereditaryNormalSyntax.normal (source P) n t.
Lemma normal_bounded P n t : bounded (normal P n t).
Proof. apply fact_bounded. Qed.
Lemma normal_rename P n t rho : rename_formula rho (normal P n t)=normal (rename_parameters rho P) (rename_term rho n) (rename_term rho t).
Proof. unfold normal;cbn [rename_formula rename_term];rewrite ArithmeticHereditaryNormalSyntax.normal_rename;reflexivity. Qed.
Lemma normal_subst P n t rho : subst_formula rho (normal P n t)=normal (subst_parameters rho P) (subst_term rho n) (subst_term rho t).
Proof. unfold normal;cbn [subst_formula subst_term];rewrite ArithmeticHereditaryNormalSyntax.normal_subst;reflexivity. Qed.
Definition source_environment P n E:=ArithmeticHereditaryNormalSyntax.environment (source P) n E.
Lemma source_environment_bounded P n E : bounded (source_environment P n E).
Proof. apply fact_bounded. Qed.
Lemma source_environment_rename P n E rho : rename_formula rho (source_environment P n E)=source_environment (rename_parameters rho P) (rename_term rho n) (rename_term rho E).
Proof. unfold source_environment;cbn [rename_formula rename_term];rewrite ArithmeticHereditaryNormalSyntax.environment_rename;reflexivity. Qed.
Lemma source_environment_subst P n E rho : subst_formula rho (source_environment P n E)=source_environment (subst_parameters rho P) (subst_term rho n) (subst_term rho E).
Proof. unfold source_environment;cbn [subst_formula subst_term];rewrite ArithmeticHereditaryNormalSyntax.environment_subst;reflexivity. Qed.
Definition rooted P n E F:=ArithmeticWorkerRootState.state (lifts P) (worker_bound P) (root_exponent P)
 (range_bound P) (ArithmeticHereditaryNaturalitySetup.worker_table (transport P)) n E F.
Lemma rooted_bounded P n E F : bounded (rooted P n E F).
Proof. apply ArithmeticWorkerRootState.state_bounded. Qed.
Lemma rooted_rename P n E F rho : rename_formula rho (rooted P n E F)=rooted (rename_parameters rho P) (rename_term rho n) (rename_term rho E) (rename_term rho F).
Proof. unfold rooted;rewrite ArithmeticWorkerRootState.state_rename,root_exponent_rename;reflexivity. Qed.
Lemma rooted_subst P n E F rho : subst_formula rho (rooted P n E F)=rooted (subst_parameters rho P) (subst_term rho n) (subst_term rho E) (subst_term rho F).
Proof. unfold rooted;rewrite ArithmeticWorkerRootState.state_subst,root_exponent_subst;reflexivity. Qed.
Definition shifted P k t v:=ArithmeticHereditaryNaturalitySetup.shifted (transport P) k t v.
Lemma shifted_bounded P k t v : bounded (shifted P k t v).
Proof. apply fact_bounded. Qed.
Lemma shifted_rename P k t v rho : rename_formula rho (shifted P k t v)=shifted (rename_parameters rho P) (rename_term rho k) (rename_term rho t) (rename_term rho v).
Proof. unfold shifted;cbn [rename_formula rename_term];rewrite ArithmeticHereditaryNaturalitySetup.shifted_rename;reflexivity. Qed.
Lemma shifted_subst P k t v rho : subst_formula rho (shifted P k t v)=shifted (subst_parameters rho P) (subst_term rho k) (subst_term rho t) (subst_term rho v).
Proof. unfold shifted;cbn [subst_formula subst_term];rewrite ArithmeticHereditaryNaturalitySetup.shifted_subst;reflexivity. Qed.
Definition replace_witness P r n k F t v:=ArithmeticWorkerTransportSyntax.certificate (transport P) (destination_bound P) (destination_table P) r n k F t v.
Lemma replace_witness_bounded P r n k F t v : bounded (replace_witness P r n k F t v).
Proof. apply ArithmeticWorkerTransportSyntax.certificate_bounded. Qed.
Lemma replace_witness_rename P r n k F t v rho : rename_formula rho (replace_witness P r n k F t v)=replace_witness (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho k) (rename_term rho F) (rename_term rho t) (rename_term rho v).
Proof. unfold replace_witness;cbn [rename_formula rename_term];rewrite ArithmeticWorkerTransportSyntax.certificate_rename;reflexivity. Qed.
Lemma replace_witness_subst P r n k F t v rho : subst_formula rho (replace_witness P r n k F t v)=replace_witness (subst_parameters rho P) (subst_term rho r) (subst_term rho n) (subst_term rho k) (subst_term rho F) (subst_term rho t) (subst_term rho v).
Proof. unfold replace_witness;cbn [subst_formula subst_term];rewrite ArithmeticWorkerTransportSyntax.certificate_subst;reflexivity. Qed.
Definition application_witness P r n f u k v:=ArithmeticWorkerTransportResults.application (transport P) (destination_bound P) (destination_table P) r n f u k v.
Lemma application_witness_bounded P r n f u k v : bounded (application_witness P r n f u k v).
Proof. apply ArithmeticWorkerTransportResults.result_bounded. Qed.
Lemma application_witness_rename P r n f u k v rho : rename_formula rho (application_witness P r n f u k v)=application_witness (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho f) (rename_term rho u) (rename_term rho k) (rename_term rho v).
Proof. unfold application_witness, ArithmeticWorkerTransportResults.application;cbn [rename_formula rename_term];rewrite ArithmeticWorkerTransportResults.result_rename;reflexivity. Qed.
Lemma application_witness_subst P r n f u k v rho : subst_formula rho (application_witness P r n f u k v)=application_witness (subst_parameters rho P) (subst_term rho r) (subst_term rho n) (subst_term rho f) (subst_term rho u) (subst_term rho k) (subst_term rho v).
Proof. unfold application_witness, ArithmeticWorkerTransportResults.application;cbn [subst_formula subst_term];rewrite ArithmeticWorkerTransportResults.result_subst;reflexivity. Qed.
Definition substitution_witness P r m n t u k v:=ArithmeticWorkerTransportResults.substitution (transport P) (destination_bound P) (destination_table P) r m n t u k v.
Lemma substitution_witness_bounded P r m n t u k v : bounded (substitution_witness P r m n t u k v).
Proof. apply ArithmeticWorkerTransportResults.result_bounded. Qed.
Lemma substitution_witness_rename P r m n t u k v rho : rename_formula rho (substitution_witness P r m n t u k v)=substitution_witness (rename_parameters rho P) (rename_term rho r) (rename_term rho m) (rename_term rho n) (rename_term rho t) (rename_term rho u) (rename_term rho k) (rename_term rho v).
Proof. unfold substitution_witness, ArithmeticWorkerTransportResults.substitution;cbn [rename_formula rename_term];rewrite ArithmeticWorkerTransportResults.result_rename;reflexivity. Qed.
Lemma substitution_witness_subst P r m n t u k v rho : subst_formula rho (substitution_witness P r m n t u k v)=substitution_witness (subst_parameters rho P) (subst_term rho r) (subst_term rho m) (subst_term rho n) (subst_term rho t) (subst_term rho u) (subst_term rho k) (subst_term rho v).
Proof. unfold substitution_witness, ArithmeticWorkerTransportResults.substitution;cbn [subst_formula subst_term];rewrite ArithmeticWorkerTransportResults.result_subst;reflexivity. Qed.
Definition relation mode P k E F:=ArithmeticWorkerConstructionMode.environment mode (transport P) k E F.
Lemma relation_bounded mode P k E F : bounded (relation mode P k E F).
Proof. apply ArithmeticWorkerConstructionMode.environment_bounded. Qed.
Lemma relation_rename mode P k E F rho : rename_formula rho (relation mode P k E F)=relation mode (rename_parameters rho P) (rename_term rho k) (rename_term rho E) (rename_term rho F).
Proof. unfold relation;cbn [rename_formula rename_term];rewrite ArithmeticWorkerConstructionMode.environment_rename;reflexivity. Qed.
Lemma relation_subst mode P k E F rho : subst_formula rho (relation mode P k E F)=relation mode (subst_parameters rho P) (subst_term rho k) (subst_term rho E) (subst_term rho F).
Proof. unfold relation;cbn [subst_formula subst_term];rewrite ArithmeticWorkerConstructionMode.environment_subst;reflexivity. Qed.
Definition input mode P k t v:=ArithmeticWorkerConstructionMode.input mode (transport P) k t v.
Lemma input_bounded mode P k t v : bounded (input mode P k t v).
Proof. apply ArithmeticWorkerConstructionMode.input_bounded. Qed.
Lemma input_rename mode P k t v rho : rename_formula rho (input mode P k t v)=input mode (rename_parameters rho P) (rename_term rho k) (rename_term rho t) (rename_term rho v).
Proof. unfold input;cbn [rename_formula rename_term];rewrite ArithmeticWorkerConstructionMode.input_rename;reflexivity. Qed.
Lemma input_subst mode P k t v rho : subst_formula rho (input mode P k t v)=input mode (subst_parameters rho P) (subst_term rho k) (subst_term rho t) (subst_term rho v).
Proof. unfold input;cbn [subst_formula subst_term];rewrite ArithmeticWorkerConstructionMode.input_subst;reflexivity. Qed.
Definition replace_point mode P r n E t v k F s:=Imp (Le k n) (Imp (rooted P n E F) (Imp (relation mode P k E F) (Imp (input mode P k t s) (replace_witness P r (Succ n) k F s v)))).
Lemma replace_point_bounded mode P r n E t v k F s : bounded (replace_point mode P r n E t v k F s).
Proof. unfold replace_point;repeat first [apply bounded_imp|apply rooted_bounded|apply relation_bounded|apply input_bounded|apply replace_witness_bounded|constructor]. Qed.
Lemma replace_point_rename mode P r n E t v k F s rho : rename_formula rho (replace_point mode P r n E t v k F s)=replace_point mode (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v) (rename_term rho k) (rename_term rho F) (rename_term rho s).
Proof. unfold replace_point;cbn [rename_formula rename_term];rewrite !rooted_rename,!relation_rename,!input_rename,!replace_witness_rename;reflexivity. Qed.
Lemma replace_point_subst mode P r n E t v k F s rho : subst_formula rho (replace_point mode P r n E t v k F s)=replace_point mode (subst_parameters rho P) (subst_term rho r) (subst_term rho n) (subst_term rho E) (subst_term rho t) (subst_term rho v) (subst_term rho k) (subst_term rho F) (subst_term rho s).
Proof. unfold replace_point;cbn [subst_formula subst_term];rewrite !rooted_subst,!relation_subst,!input_subst,!replace_witness_subst;reflexivity. Qed.
Definition apply_point P r n f u v k g z:=Imp (Le k n) (Imp (shifted P k f g) (Imp (shifted P k u z) (application_witness P r (Succ n) g z k v))).
Lemma apply_point_bounded P r n f u v k g z : bounded (apply_point P r n f u v k g z).
Proof. unfold apply_point;repeat first [apply bounded_imp|apply shifted_bounded|apply application_witness_bounded|constructor]. Qed.
Lemma apply_point_rename P r n f u v k g z rho : rename_formula rho (apply_point P r n f u v k g z)=apply_point (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho f) (rename_term rho u) (rename_term rho v) (rename_term rho k) (rename_term rho g) (rename_term rho z).
Proof. unfold apply_point;cbn [rename_formula rename_term];rewrite !shifted_rename,!application_witness_rename;reflexivity. Qed.
Lemma apply_point_subst P r n f u v k g z rho : subst_formula rho (apply_point P r n f u v k g z)=apply_point (subst_parameters rho P) (subst_term rho r) (subst_term rho n) (subst_term rho f) (subst_term rho u) (subst_term rho v) (subst_term rho k) (subst_term rho g) (subst_term rho z).
Proof. unfold apply_point;cbn [subst_formula subst_term];rewrite !shifted_subst,!application_witness_subst;reflexivity. Qed.
Definition substitute_point P r m n t u v k s z:=Imp (Eq m Zero) (Imp (Le k n) (Imp (shifted P (Succ k) t s) (Imp (shifted P k u z) (substitution_witness P r Zero (Succ n) s z k v)))).
Lemma substitute_point_bounded P r m n t u v k s z : bounded (substitute_point P r m n t u v k s z).
Proof. unfold substitute_point;repeat first [apply bounded_imp|apply shifted_bounded|apply substitution_witness_bounded|constructor]. Qed.
Lemma substitute_point_rename P r m n t u v k s z rho : rename_formula rho (substitute_point P r m n t u v k s z)=substitute_point (rename_parameters rho P) (rename_term rho r) (rename_term rho m) (rename_term rho n) (rename_term rho t) (rename_term rho u) (rename_term rho v) (rename_term rho k) (rename_term rho s) (rename_term rho z).
Proof. unfold substitute_point;cbn [rename_formula rename_term];rewrite !shifted_rename,!substitution_witness_rename;reflexivity. Qed.
Lemma substitute_point_subst P r m n t u v k s z rho : subst_formula rho (substitute_point P r m n t u v k s z)=substitute_point (subst_parameters rho P) (subst_term rho r) (subst_term rho m) (subst_term rho n) (subst_term rho t) (subst_term rho u) (subst_term rho v) (subst_term rho k) (subst_term rho s) (subst_term rho z).
Proof. unfold substitute_point;cbn [subst_formula subst_term];rewrite !shifted_subst,!substitution_witness_subst;reflexivity. Qed.
Definition replace_range mode P r n E t v:=alls 3 (range_bound P) (replace_point mode (up_parameters 3 P) (up 3 r) (up 3 n) (up 3 E) (up 3 t) (up 3 v) (Var 2) (Var 1) (Var 0)).
Lemma replace_range_bounded mode P r n E t v : bounded (replace_range mode P r n E t v).
Proof. apply alls_bounded,replace_point_bounded. Qed.
Lemma replace_range_rename mode P r n E t v rho : rename_formula rho (replace_range mode P r n E t v)=replace_range mode (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v).
Proof. unfold replace_range;rewrite all_block_rename,replace_point_rename,range_bound_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma replace_range_subst mode P r n E t v rho : subst_formula rho (replace_range mode P r n E t v)=replace_range mode (subst_parameters rho P) (subst_term rho r) (subst_term rho n) (subst_term rho E) (subst_term rho t) (subst_term rho v).
Proof. unfold replace_range;rewrite ArithmeticUniversalBlocks.block_subst,replace_point_subst,range_bound_subst,up_parameters_subst,!lifted_up;cbn [subst_term ArithmeticGroundHornSyntax.lifts lift_subst];reflexivity. Qed.
Definition apply_range P r n f u v:=alls 3 (range_bound P) (apply_point (up_parameters 3 P) (up 3 r) (up 3 n) (up 3 f) (up 3 u) (up 3 v) (Var 2) (Var 1) (Var 0)).
Lemma apply_range_bounded P r n f u v : bounded (apply_range P r n f u v).
Proof. apply alls_bounded,apply_point_bounded. Qed.
Lemma apply_range_rename P r n f u v rho : rename_formula rho (apply_range P r n f u v)=apply_range (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho f) (rename_term rho u) (rename_term rho v).
Proof. unfold apply_range;rewrite all_block_rename,apply_point_rename,range_bound_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma apply_range_subst P r n f u v rho : subst_formula rho (apply_range P r n f u v)=apply_range (subst_parameters rho P) (subst_term rho r) (subst_term rho n) (subst_term rho f) (subst_term rho u) (subst_term rho v).
Proof. unfold apply_range;rewrite ArithmeticUniversalBlocks.block_subst,apply_point_subst,range_bound_subst,up_parameters_subst,!lifted_up;cbn [subst_term ArithmeticGroundHornSyntax.lifts lift_subst];reflexivity. Qed.
Definition substitute_range P r m n t u v:=alls 3 (range_bound P) (substitute_point (up_parameters 3 P) (up 3 r) (up 3 m) (up 3 n) (up 3 t) (up 3 u) (up 3 v) (Var 2) (Var 1) (Var 0)).
Lemma substitute_range_bounded P r m n t u v : bounded (substitute_range P r m n t u v).
Proof. apply alls_bounded,substitute_point_bounded. Qed.
Lemma substitute_range_rename P r m n t u v rho : rename_formula rho (substitute_range P r m n t u v)=substitute_range (rename_parameters rho P) (rename_term rho r) (rename_term rho m) (rename_term rho n) (rename_term rho t) (rename_term rho u) (rename_term rho v).
Proof. unfold substitute_range;rewrite all_block_rename,substitute_point_rename,range_bound_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma substitute_range_subst P r m n t u v rho : subst_formula rho (substitute_range P r m n t u v)=substitute_range (subst_parameters rho P) (subst_term rho r) (subst_term rho m) (subst_term rho n) (subst_term rho t) (subst_term rho u) (subst_term rho v).
Proof. unfold substitute_range;rewrite ArithmeticUniversalBlocks.block_subst,substitute_point_subst,range_bound_subst,up_parameters_subst,!lifted_up;cbn [subst_term ArithmeticGroundHornSyntax.lifts lift_subst];reflexivity. Qed.
Definition replace_result P r n E t v:=Imp (source_environment P n E) (And (replace_range Mapped P r n E t v) (And (replace_range SameCutoff P r n E t v) (replace_range NextCutoff P r n E t v))).
Lemma replace_result_bounded P r n E t v : bounded (replace_result P r n E t v).
Proof. unfold replace_result;repeat first [apply source_environment_bounded|apply replace_range_bounded|apply bounded_imp|apply bounded_and]. Qed.
Lemma replace_result_rename P r n E t v rho : rename_formula rho (replace_result P r n E t v)=replace_result (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho E) (rename_term rho t) (rename_term rho v).
Proof. unfold replace_result;cbn [rename_formula rename_term];rewrite !source_environment_rename,!replace_range_rename;reflexivity. Qed.
Lemma replace_result_subst P r n E t v rho : subst_formula rho (replace_result P r n E t v)=replace_result (subst_parameters rho P) (subst_term rho r) (subst_term rho n) (subst_term rho E) (subst_term rho t) (subst_term rho v).
Proof. unfold replace_result;cbn [subst_formula subst_term];rewrite !source_environment_subst,!replace_range_subst;reflexivity. Qed.
Definition apply_result P r n f u v:=Imp (normal P n f) (Imp (normal P n u) (apply_range P r n f u v)).
Lemma apply_result_bounded P r n f u v : bounded (apply_result P r n f u v).
Proof. unfold apply_result;repeat first [apply normal_bounded|apply apply_range_bounded|apply bounded_imp|apply bounded_and]. Qed.
Lemma apply_result_rename P r n f u v rho : rename_formula rho (apply_result P r n f u v)=apply_result (rename_parameters rho P) (rename_term rho r) (rename_term rho n) (rename_term rho f) (rename_term rho u) (rename_term rho v).
Proof. unfold apply_result;cbn [rename_formula rename_term];rewrite !normal_rename,!apply_range_rename;reflexivity. Qed.
Lemma apply_result_subst P r n f u v rho : subst_formula rho (apply_result P r n f u v)=apply_result (subst_parameters rho P) (subst_term rho r) (subst_term rho n) (subst_term rho f) (subst_term rho u) (subst_term rho v).
Proof. unfold apply_result;cbn [subst_formula subst_term];rewrite !normal_subst,!apply_range_subst;reflexivity. Qed.
Definition substitute_result P r m n t u v:=Imp (normal P n u) (substitute_range P r m n t u v).
Lemma substitute_result_bounded P r m n t u v : bounded (substitute_result P r m n t u v).
Proof. unfold substitute_result;repeat first [apply normal_bounded|apply substitute_range_bounded|apply bounded_imp|apply bounded_and]. Qed.
Lemma substitute_result_rename P r m n t u v rho : rename_formula rho (substitute_result P r m n t u v)=substitute_result (rename_parameters rho P) (rename_term rho r) (rename_term rho m) (rename_term rho n) (rename_term rho t) (rename_term rho u) (rename_term rho v).
Proof. unfold substitute_result;cbn [rename_formula rename_term];rewrite !normal_rename,!substitute_range_rename;reflexivity. Qed.
Lemma substitute_result_subst P r m n t u v rho : subst_formula rho (substitute_result P r m n t u v)=substitute_result (subst_parameters rho P) (subst_term rho r) (subst_term rho m) (subst_term rho n) (subst_term rho t) (subst_term rho u) (subst_term rho v).
Proof. unfold substitute_result;cbn [subst_formula subst_term];rewrite !normal_subst,!substitute_range_subst;reflexivity. Qed.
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
Proof. unfold replace_at;rewrite ArithmeticUniversalBlocks.block_subst,replace_case_subst,up_parameters_subst,!lifted_up;cbn [subst_term ArithmeticGroundHornSyntax.lifts lift_subst];reflexivity. Qed.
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
Proof. unfold apply_at;rewrite ArithmeticUniversalBlocks.block_subst,apply_case_subst,up_parameters_subst,!lifted_up;cbn [subst_term ArithmeticGroundHornSyntax.lifts lift_subst];reflexivity. Qed.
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
Proof. unfold substitute_at;rewrite ArithmeticUniversalBlocks.block_subst,substitute_case_subst,up_parameters_subst,!lifted_up;cbn [subst_term ArithmeticGroundHornSyntax.lifts lift_subst];reflexivity. Qed.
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
End ArithmeticBoundedWorkerSyntax.
Print Assumptions ArithmeticBoundedWorkerSyntax.property_bounded.
Print Assumptions ArithmeticBoundedWorkerSyntax.property_inst.
