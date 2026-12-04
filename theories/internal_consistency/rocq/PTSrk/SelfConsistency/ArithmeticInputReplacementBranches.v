(** All five original source clauses construct destination replacement.
    The induction is over source input code; destination success is a conclusion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticWorkerTransportBinders ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds ArithmeticWorkerConstructionOperations ArithmeticInputReplacementSyntax ArithmeticInputReplacementLeaves ArithmeticInputReplacementNodes.
Module ArithmeticInputReplacementBranches.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticWorkerTransportBinders.ArithmeticWorkerTransportBinders ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticInputReplacementSyntax.ArithmeticInputReplacementSyntax.
Lemma binder_size tg : local_count (body (replace_binder tg))=8.
Proof. destruct tg;reflexivity. Qed.
Definition sort_branch G P J r n E x u k F s (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E x u))
 (HK:derives G (Le k n)) (HR:derives G (rooted P n F)) (HI:derives G (inserted P J k E F))
 (HS:derives G (shifted P k x s)) (BS:derives G (Le s (range_bound P))) :
 branch replace_sort G (worker_bound P) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) (target_call P r n F s u).
Proof.
 pose proof (push 4 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 4 (worker_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite source_call_rename in PHF.
 pose proof (push 4 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;rewrite ?range_bound_rename in PHK.
 pose proof (push 4 (worker_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite rooted_rename in PHR.
 pose proof (push 4 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
 pose proof (push 4 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
 pose proof (push 4 (worker_bound P) G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula] in PBS;rewrite ?range_bound_rename in PBS.
 unfold branch;unfold raise;rewrite target_call_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C replace_sort (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [r;n;E;x;u] 0 eq_refl (here _ _)) as ER;
 pose proof (argument C replace_sort (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [r;n;E;x;u] 1 eq_refl (here _ _)) as EN;
 pose proof (argument C replace_sort (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [r;n;E;x;u] 2 eq_refl (here _ _)) as EE;
 pose proof (argument C replace_sort (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [r;n;E;x;u] 3 eq_refl (here _ _)) as EX;
 pose proof (argument C replace_sort (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;unary TSort (Var 3);unary TSort (Var 3)] [r;n;E;x;u] 4 eq_refl (here _ _)) as EU;
 pose proof (external_premise C replace_sort (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) 0 Scope [Var 1;unary TSort (Var 3)] ltac:(cbn;lia) eq_refl (here _ _)) as HS0 end.
 cbn [nth] in ER,EN,EE,EX,EU.
 match goal with |-derives ?C _=>
 assert (SH:derives C (shifted (up_parameters 4 P) (up 4 k) (unary TSort (Var 3)) (up 4 s))) by
  (eapply ArithmeticFactTransport.transport;[|apply under;exact PHS];split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply eq_reflexivity|exact tt]]]);
 assert (SF:derives C (source_call (up_parameters 4 P) (up 4 r) (up 4 n) (up 4 E) (unary TSort (Var 3)) (unary TSort (Var 3)))) by
  (eapply ArithmeticFactTransport.transport;[|apply under;exact PHF];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply symmetry;exact EU|exact tt]]]]]);
 assert (OS:derives C (fact (ArithmeticHereditaryNormalSetup.syntax_table (source (up_parameters 4 P))) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source (up_parameters 4 P)))) Scope [(up 4 n);unary TSort (Var 3)])) by
  (eapply ArithmeticFactTransport.transport;[|exact HS0];split;[exact EN|split;[apply eq_reflexivity|exact tt]]) end.
 eapply ArithmeticFactTransport.transport;[|
 exact (ArithmeticInputReplacementLeaves.sort _ (up_parameters 4 P) (up 4 J) (up 4 r) (up 4 n) (up 4 E) (Var 3) (up 4 k) (up 4 F) (up 4 s) (under _ _ _ PHM) SF OS
 (ArithmeticWorkerConstructionOperations.state_bound _ (up_parameters 4 P) (up 4 n) (up 4 F) (core_conditions _ _ _ (under _ _ _ PHM)) (under _ _ _ PHR)) SH)].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]]].
Defined.
Definition variable_branch G P J r n E x u k F s (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E x u))
 (HK:derives G (Le k n)) (HR:derives G (rooted P n F)) (HI:derives G (inserted P J k E F))
 (HS:derives G (shifted P k x s)) (BS:derives G (Le s (range_bound P))) :
 branch replace_variable G (worker_bound P) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) (target_call P r n F s u).
Proof.
 pose proof (push 6 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 6 (worker_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite source_call_rename in PHF.
 pose proof (push 6 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;rewrite ?range_bound_rename in PHK.
 pose proof (push 6 (worker_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite rooted_rename in PHR.
 pose proof (push 6 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
 pose proof (push 6 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
 pose proof (push 6 (worker_bound P) G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula] in PBS;rewrite ?range_bound_rename in PBS.
 unfold branch;unfold raise;rewrite target_call_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C replace_variable (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;x;u] 0 eq_refl (here _ _)) as ER;
 pose proof (argument C replace_variable (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;x;u] 1 eq_refl (here _ _)) as EN;
 pose proof (argument C replace_variable (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;x;u] 2 eq_refl (here _ _)) as EE;
 pose proof (argument C replace_variable (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;x;u] 3 eq_refl (here _ _)) as EX;
 pose proof (argument C replace_variable (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;unary TVar (Var 3);Var 5] [r;n;E;x;u] 4 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C replace_variable (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) 0 (slot EnvGet) [Var 2;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HG0;
 pose proof (external_premise C replace_variable (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) 0 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HN end.
 cbn [nth] in ER,EN,EE,EX,EU.
 match goal with |-derives ?C _=>
 assert (SH:derives C (shifted (up_parameters 6 P) (up 6 k) (unary TVar (Var 3)) (up 6 s))) by
  (eapply ArithmeticFactTransport.transport;[|apply under;exact PHS];split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply eq_reflexivity|exact tt]]]);
 assert (SF:derives C (source_call (up_parameters 6 P) (up 6 r) (up 6 n) (up 6 E) (unary TVar (Var 3)) (Var 5))) by
  (eapply ArithmeticFactTransport.transport;[|apply under;exact PHF];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply symmetry;exact EU|exact tt]]]]]);
 assert (HG:derives C (fact (worker_table (up_parameters 6 P)) (Succ (worker_bound (up_parameters 6 P))) (slot EnvGet) [(up 6 E);Var 4;Var 5])) by
  (eapply ArithmeticFactTransport.transport;[|exact HG0];split;[exact EE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]) end.
 eapply ArithmeticFactTransport.transport;[|
 eapply (ArithmeticInputReplacementLeaves.variable _ (up_parameters 6 P) (up 6 J));[apply under;exact PHM|exact SF|exact HN|exact HG| | |apply under;exact PBS|apply under;exact PHI|exact SH]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]]].
 - eapply transitive;[apply under;exact PHK|exact (ArithmeticWorkerConstructionBounds.source_field _ (up_parameters 6 P) Replace _ 1 (core_conditions _ _ _ (under _ _ _ PHM)) SF)].
 - eapply ArithmeticWorkerConstructionOperations.state_bound;[eapply core_conditions;apply under;exact PHM|apply under;exact PHR].
Defined.
Definition binder_branch G P J lam r n E x u k F s (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E x u))
 (HP:derives G (before (property P J) x))
 (HK:derives G (Le k n)) (HR:derives G (rooted P n F)) (HI:derives G (inserted P J k E F))
 (HS:derives G (shifted P k x s)) (BS:derives G (Le s (range_bound P))) :
 branch (replace_binder (tag (binder_node lam))) G (worker_bound P) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) (target_call P r n F s u).
Proof.
 pose proof (push 8 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 8 (worker_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite source_call_rename in PHF.
 pose proof (push 8 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;rewrite ?range_bound_rename in PHK.
 pose proof (push 8 (worker_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite rooted_rename in PHR.
 pose proof (push 8 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
 pose proof (push 8 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
 pose proof (push 8 (worker_bound P) G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula] in PBS;rewrite ?range_bound_rename in PBS.
 pose proof (push 8 (worker_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 unfold branch;rewrite binder_size;unfold raise;rewrite target_call_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (replace_binder (tag (binder_node lam))) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;binary (tag (binder_node lam)) (Var 3) (Var 4);binary (tag (binder_node lam)) (Var 5) (Var 6)] [r;n;E;x;u] 0 eq_refl (here _ _)) as ER;
 pose proof (argument C (replace_binder (tag (binder_node lam))) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;binary (tag (binder_node lam)) (Var 3) (Var 4);binary (tag (binder_node lam)) (Var 5) (Var 6)] [r;n;E;x;u] 1 eq_refl (here _ _)) as EN;
 pose proof (argument C (replace_binder (tag (binder_node lam))) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;binary (tag (binder_node lam)) (Var 3) (Var 4);binary (tag (binder_node lam)) (Var 5) (Var 6)] [r;n;E;x;u] 2 eq_refl (here _ _)) as EE;
 pose proof (argument C (replace_binder (tag (binder_node lam))) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;binary (tag (binder_node lam)) (Var 3) (Var 4);binary (tag (binder_node lam)) (Var 5) (Var 6)] [r;n;E;x;u] 3 eq_refl (here _ _)) as EX;
 pose proof (argument C (replace_binder (tag (binder_node lam))) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;binary (tag (binder_node lam)) (Var 3) (Var 4);binary (tag (binder_node lam)) (Var 5) (Var 6)] [r;n;E;x;u] 4 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C (replace_binder (tag (binder_node lam))) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HA0;
 pose proof (recursive_premise C (replace_binder (tag (binder_node lam))) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) 1 (slot EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as HX0;
 pose proof (recursive_premise C (replace_binder (tag (binder_node lam))) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) 2 (slot Replace) [Var 0;Succ (Var 1);binary GExtend (Var 7) (unary TVar (nc 0));Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HB0 end.
 rewrite binder_size in ER,EN,EE,EX,EU,HA0,HX0,HB0.
 cbn [nth] in ER,EN,EE,EX,EU.
 match goal with |-derives ?C _=>
 assert (SH:derives C (shifted (up_parameters 8 P) (up 8 k) (binary (tag (binder_node lam)) (Var 3) (Var 4)) (up 8 s))) by
  (eapply ArithmeticFactTransport.transport;[|apply under;exact PHS];split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply eq_reflexivity|exact tt]]]);
 assert (SF:derives C (source_call (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 E) (binary (tag (binder_node lam)) (Var 3) (Var 4)) (binary (tag (binder_node lam)) (Var 5) (Var 6)))) by
  (eapply ArithmeticFactTransport.transport;[|apply under;exact PHF];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply symmetry;exact EU|exact tt]]]]]);
 assert (HA:derives C (source_call (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 E) (Var 3) (Var 5))) by
  (eapply ArithmeticFactTransport.transport;[|exact HA0];split;[exact ER|split;[exact EN|split;[exact EE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]);
 assert (HB:derives C (source_call (up_parameters 8 P) (up 8 r) (Succ (up 8 n)) (binary GExtend (Var 7) (unary TVar (nc 0))) (Var 4) (Var 6))) by
  (eapply ArithmeticFactTransport.transport;[|exact HB0];split;[exact ER|split;[apply successor;exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]);
 assert (HX:derives C (fact (worker_table (up_parameters 8 P)) (Succ (worker_bound (up_parameters 8 P))) (slot EnvShift) [(up 8 E);Var 7])) by
  (eapply ArithmeticFactTransport.transport;[|exact HX0];split;[exact EE|split;[apply eq_reflexivity|exact tt]]) end.
 eapply ArithmeticFactTransport.transport;[|
 eapply (ArithmeticInputReplacementNodes.binder _ (up_parameters 8 P) (up 8 J) lam);
 [apply under;exact PHM|exact SF|exact HA|exact HB|exact HX| | |apply under;exact PHK|apply under;exact PHR|apply under;exact PHI|apply under;exact PBS|exact SH]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]]].
 - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact EX|apply first_bound]].
 - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact EX|apply second_bound]].
Defined.
Definition application_branch G P J r n E x u k F s (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E x u))
 (HP:derives G (before (property P J) x))
 (HK:derives G (Le k n)) (HR:derives G (rooted P n F)) (HI:derives G (inserted P J k E F))
 (HS:derives G (shifted P k x s)) (BS:derives G (Le s (range_bound P))) :
 branch replace_application G (worker_bound P) (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) (target_call P r n F s u).
Proof.
 pose proof (push 8 (worker_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 8 (worker_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite source_call_rename in PHF.
 pose proof (push 8 (worker_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [rename_formula] in PHK;rewrite ?range_bound_rename in PHK.
 pose proof (push 8 (worker_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite rooted_rename in PHR.
 pose proof (push 8 (worker_bound P) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
 pose proof (push 8 (worker_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite shifted_rename in PHS.
 pose proof (push 8 (worker_bound P) G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula] in PBS;rewrite ?range_bound_rename in PBS.
 pose proof (push 8 (worker_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 unfold branch;unfold raise;rewrite target_call_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C replace_application (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;x;u] 0 eq_refl (here _ _)) as ER;
 pose proof (argument C replace_application (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;x;u] 1 eq_refl (here _ _)) as EN;
 pose proof (argument C replace_application (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;x;u] 2 eq_refl (here _ _)) as EE;
 pose proof (argument C replace_application (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;x;u] 3 eq_refl (here _ _)) as EX;
 pose proof (argument C replace_application (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (slot Replace) [Var 0;Var 1;Var 2;binary TApp (Var 3) (Var 4);Var 7] [r;n;E;x;u] 4 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C replace_application (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) 0 (slot Replace) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HA0;
 pose proof (recursive_premise C replace_application (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) 1 (slot Replace) [Var 0;Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HB0;
 pose proof (recursive_premise C replace_application (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) (worker_table P) (Succ (worker_bound P)) (query Replace [r;n;E;x;u]) 2 (slot Apply) [Var 0;Var 1;Var 5;Var 6;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as HC0 end.
 cbn [nth] in ER,EN,EE,EX,EU.
 match goal with |-derives ?C _=>
 assert (SH:derives C (shifted (up_parameters 8 P) (up 8 k) (binary TApp (Var 3) (Var 4)) (up 8 s))) by
  (eapply ArithmeticFactTransport.transport;[|apply under;exact PHS];split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply eq_reflexivity|exact tt]]]);
 assert (SF:derives C (source_call (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 E) (binary TApp (Var 3) (Var 4)) (Var 7))) by
  (eapply ArithmeticFactTransport.transport;[|apply under;exact PHF];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply symmetry;exact EU|exact tt]]]]]);
 assert (HA:derives C (source_call (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 E) (Var 3) (Var 5))) by
  (eapply ArithmeticFactTransport.transport;[|exact HA0];split;[exact ER|split;[exact EN|split;[exact EE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]);
 assert (HB:derives C (source_call (up_parameters 8 P) (up 8 r) (up 8 n) (up 8 E) (Var 4) (Var 6))) by
  (eapply ArithmeticFactTransport.transport;[|exact HB0];split;[exact ER|split;[exact EN|split;[exact EE|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]);
 assert (HC:derives C (fact (worker_table (up_parameters 8 P)) (Succ (worker_bound (up_parameters 8 P))) (slot Apply) [(up 8 r);(up 8 n);Var 5;Var 6;Var 7])) by
  (eapply ArithmeticFactTransport.transport;[|exact HC0];split;[exact ER|split;[exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]) end.
 eapply ArithmeticFactTransport.transport;[|
 eapply (ArithmeticInputReplacementNodes.application _ (up_parameters 8 P) (up 8 J));
 [apply under;exact PHM|exact SF|exact HA|exact HB|exact HC| | |apply under;exact PHK|apply under;exact PHR|apply under;exact PHI|apply under;exact PBS|exact SH]].
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]]].
 - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact EX|apply first_bound]].
 - eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact EX|apply second_bound]].
Defined.
End ArithmeticInputReplacementBranches.
Print Assumptions ArithmeticInputReplacementBranches.binder_branch.
Print Assumptions ArithmeticInputReplacementBranches.application_branch.
