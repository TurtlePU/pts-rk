(** Literal support through an actual neutral or contracting application.
    The substituted body is recovered from the constructor in the function
    witness. Its worker support comes from the strictly smaller rank. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDigitSubstitution ArithmeticFormulaActions
 ArithmeticPrefixRules ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTermNodesBounds ArithmeticArgumentPruning ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticRelativeHornArguments ArithmeticRelativeHornCases ArithmeticRelativeHornSyntax
 ArithmeticFactTransport ArithmeticTermNodesProgram ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesSetup
 ArithmeticWorkerBodyZeroProjection ArithmeticWorkerBodyIdentityCounts ArithmeticWorkerBodySortSetup ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortReset ArithmeticWorkerBodySortViews ArithmeticWorkerBodySortWorkerSyntax ArithmeticInductionSyntax.
Module ArithmeticWorkerBodySortApply.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticWorkerBodySortSetup.ArithmeticWorkerBodySortSetup ArithmeticWorkerBodySortWorkerSyntax.ArithmeticWorkerBodySortWorkerSyntax.
Definition node G P q t u (M:derives G (conditions P)) (B:derives G (Le (binary (ArithmeticBinaryConstructors.tag q) t u) (worker_bound P)))
 (F:derives G (entry P t)) (U:derives G (entry P u)) : derives G (entry P (binary (ArithmeticBinaryConstructors.tag q) t u)).
Proof. eapply ArithmeticWorkerBodySortSupport.node;[exact (support_model _ _ M)|exact F|exact U|exact (term_head _ _ _ M B)]. Defined.
Definition fields G P q t u (M:derives G (conditions P)) (F:derives G (entry P (binary (ArithmeticBinaryConstructors.tag q) t u))) :
 derives G (And (entry P t) (entry P u)).
Proof. exact (ArithmeticWorkerBodySortViews.children _ q _ _ _ _ _ (support_model _ _ M) F). Defined.
Definition neutral G P f u v (M:derives G (conditions P)) (B:derives G (Le v (worker_bound P)))
 (EV:derives G (Eq v (binary TApp f u))) (F:derives G (entry P f)) (U:derives G (entry P u)) : derives G (entry P v).
Proof. eapply entry_equal;[apply symmetry;exact EV|].
 eapply (node _ _ ArithmeticBinaryConstructors.AppNode);[exact M|eapply left_equality;[exact EV|exact B]|exact F|exact U]. Defined.
Definition substituted G P H r n t u v (M:derives G (conditions P)) (MW:derives G (worker P H))
 (I:derives G (level P H r)) (T:derives G (entry P t)) (U:derives G (entry P u))
 (F:derives G (ArithmeticHereditaryFacts.fact H (Succ (worker_bound P)) SubstituteForm [r;Zero;n;t;u;v])) : derives G (entry P v).
Proof.
 eapply (ArithmeticHereditaryFacts.cases _ SubstituteForm (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) H (Succ (worker_bound P))
 [r;Zero;n;t;u;v]);[|exact MW|exact F]. split;[|exact tt].
 pose proof (push 7 (worker_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (worker_bound P) G _ MW) as PW;unfold raise in PW;rewrite worker_rename in PW.
 pose proof (push 7 (worker_bound P) G _ I) as PI;unfold raise in PI;rewrite level_rename in PI.
 pose proof (push 7 (worker_bound P) G _ T) as PT;unfold raise in PT;rewrite entry_rename in PT.
 pose proof (push 7 (worker_bound P) G _ U) as PU;unfold raise in PU;rewrite entry_rename in PU.
 unfold branch,raise;rewrite entry_rename.
 let args:=constr:([Var 0;Var 1;Var 2;Var 3;Var 4;Var 5]) in
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [r;Zero;n;t;u;v] 0 ER;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [r;Zero;n;t;u;v] 1 EZ;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [r;Zero;n;t;u;v] 3 ET;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [r;Zero;n;t;u;v] 4 EU;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [r;Zero;n;t;u;v] 5 EV.
 ArithmeticWorkerBodyZeroProjection.recursive_at substitute_form 0 Push [Var 1;Var 2;Var 4;Var 6] hp.
 ArithmeticWorkerBodyZeroProjection.recursive_at substitute_form 1 Replace [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5] hr.
 eapply entry_equal;[exact EV|]. eapply (use_level _ (up_parameters 7 P) (up 7 H) (up 7 r) (Add (Var 1) (Var 2)) (Var 6) (Var 3));[relax PI| | |].
 - eapply ArithmeticFactTransport.transport;[|exact hr]. split;[exact ER|repeat (split;[apply eq_reflexivity|]);exact tt].
 - eapply entry_equal;[apply symmetry;exact ET|relax PT].
 - eapply (ArithmeticWorkerBodySortReset.bounded_push _ _ (up 7 H) (Var 2) (Var 4));[relax PM|relax PW|eapply entry_equal;[apply symmetry;exact EU|relax PU]|].
   eapply ArithmeticFactTransport.transport;[|exact hp]. split;[exact EZ|repeat (split;[apply eq_reflexivity|]);exact tt].
Defined.
Ltac under_rule h w ctx M MW I F U V :=
   pose proof (push h w ctx _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM;
   pose proof (push h w ctx _ MW) as PW;unfold raise in PW;rewrite worker_rename in PW;
   pose proof (push h w ctx _ I) as PI;unfold raise in PI;rewrite ArithmeticInductionSyntax.before_rename,ranks_rename in PI;
   pose proof (push h w ctx _ F) as PF;unfold raise in PF;rewrite entry_rename in PF;
   pose proof (push h w ctx _ U) as PU;unfold raise in PU;rewrite entry_rename in PU;
   pose proof (push h w ctx _ V) as PV;unfold raise in PV;cbn [rename_formula] in PV;
   unfold branch,raise;rewrite entry_rename.

Definition apply G P H r n f u v
 (M:derives G (conditions P)) (MW:derives G (worker P H))
 (I:derives G (ArithmeticInductionSyntax.before (ranks P H) r))
 (F:derives G (entry P f))
 (U:derives G (entry P u))
 (A:derives G (ArithmeticHereditaryFacts.fact H (Succ (worker_bound P)) Apply [r;n;f;u;v])) : derives G (entry P v).
Proof.
 pose proof (ArithmeticHereditaryConstructors.recursive_field G _ H Apply [r;n;f;u;v] 4 A) as V;cbn [nth] in V.
 eapply (ArithmeticHereditaryFacts.cases _ Apply (worker_bound P) (syntax_table P) (Succ (syntax_bound P)) H (Succ (worker_bound P)) [r;n;f;u;v]);[|exact MW|exact A].
 split;[|]. 
 { under_rule 4 (worker_bound P) G M MW I F U V.
   let args:=constr:([Var 0;Var 1;unary TSort (Var 2);Var 3;binary TApp (unary TSort (Var 2)) (Var 3)]) in
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TSort) Apply args [r;n;f;u;v] 0 ER;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TSort) Apply args [r;n;f;u;v] 1 EN;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TSort) Apply args [r;n;f;u;v] 2 EF;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TSort) Apply args [r;n;f;u;v] 3 EU;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TSort) Apply args [r;n;f;u;v] 4 EV.
   eapply neutral;[relax PM|relax PV| |relax PF|relax PU].
   eapply transitivity;[apply symmetry;exact EV|apply ArithmeticBinaryConstructors.binary_equal;assumption]. }
 split;[|]. 
 { under_rule 4 (worker_bound P) G M MW I F U V.
   let args:=constr:([Var 0;Var 1;unary TVar (Var 2);Var 3;binary TApp (unary TVar (Var 2)) (Var 3)]) in
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TVar) Apply args [r;n;f;u;v] 0 ER;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TVar) Apply args [r;n;f;u;v] 1 EN;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TVar) Apply args [r;n;f;u;v] 2 EF;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TVar) Apply args [r;n;f;u;v] 3 EU;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_leaf TVar) Apply args [r;n;f;u;v] 4 EV.
   eapply neutral;[relax PM|relax PV| |relax PF|relax PU].
   eapply transitivity;[apply symmetry;exact EV|apply ArithmeticBinaryConstructors.binary_equal;assumption]. }
 split;[|]. 
 { under_rule 5 (worker_bound P) G M MW I F U V.
   let args:=constr:([Var 0;Var 1;binary TPi (Var 2) (Var 3);Var 4;binary TApp (binary TPi (Var 2) (Var 3)) (Var 4)]) in
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TPi) Apply args [r;n;f;u;v] 0 ER;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TPi) Apply args [r;n;f;u;v] 1 EN;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TPi) Apply args [r;n;f;u;v] 2 EF;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TPi) Apply args [r;n;f;u;v] 3 EU;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TPi) Apply args [r;n;f;u;v] 4 EV.
   eapply neutral;[relax PM|relax PV| |relax PF|relax PU].
   eapply transitivity;[apply symmetry;exact EV|apply ArithmeticBinaryConstructors.binary_equal;assumption]. }
 split;[|]. 
 { under_rule 5 (worker_bound P) G M MW I F U V.
   let args:=constr:([Var 0;Var 1;binary TApp (Var 2) (Var 3);Var 4;binary TApp (binary TApp (Var 2) (Var 3)) (Var 4)]) in
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TApp) Apply args [r;n;f;u;v] 0 ER;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TApp) Apply args [r;n;f;u;v] 1 EN;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TApp) Apply args [r;n;f;u;v] 2 EF;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TApp) Apply args [r;n;f;u;v] 3 EU;
   ArithmeticWorkerBodyZeroProjection.argument_at (apply_node TApp) Apply args [r;n;f;u;v] 4 EV.
   eapply neutral;[relax PM|relax PV| |relax PF|relax PU].
   eapply transitivity;[apply symmetry;exact EV|apply ArithmeticBinaryConstructors.binary_equal;assumption]. }
 split;[|]. 
 { under_rule 6 (worker_bound P) G M MW I F U V.
   let args:=constr:([Succ (Var 0);Var 1;binary TLam (Var 2) (Var 3);Var 4;Var 5]) in
   ArithmeticWorkerBodyZeroProjection.argument_at apply_beta Apply args [r;n;f;u;v] 0 ER;
   ArithmeticWorkerBodyZeroProjection.argument_at apply_beta Apply args [r;n;f;u;v] 1 EN;
   ArithmeticWorkerBodyZeroProjection.argument_at apply_beta Apply args [r;n;f;u;v] 2 EF;
   ArithmeticWorkerBodyZeroProjection.argument_at apply_beta Apply args [r;n;f;u;v] 3 EU;
   ArithmeticWorkerBodyZeroProjection.argument_at apply_beta Apply args [r;n;f;u;v] 4 EV.
   ArithmeticWorkerBodyZeroProjection.recursive_at apply_beta 0 SubstituteForm [Var 0;Zero;Var 1;Var 3;Var 4;Var 5] sub.
   eapply (substituted _ (up_parameters 6 P) (up 6 H) (Var 0) (Var 1) (Var 3) (Var 4));[relax PM|relax PW| | | |].
   - eapply rank_before;[relax PI|eapply right_equality;[exact ER|apply reflexive]].
   - eapply and_right;eapply (fields _ _ ArithmeticBinaryConstructors.LamNode (Var 2) (Var 3));[relax PM|].
     eapply entry_equal;[apply symmetry;exact EF|relax PF].
   - eapply entry_equal;[apply symmetry;exact EU|relax PU].
   - eapply ArithmeticFactTransport.transport;[|exact sub]. do 5 (split;[apply eq_reflexivity|]);split;[exact EV|exact tt]. }
 exact tt.
Defined.
End ArithmeticWorkerBodySortApply.
