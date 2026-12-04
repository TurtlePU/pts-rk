(** Construct actual replacement after input insertion at sort and variable
    leaves. Lookup insertion is constructive and retains the original value. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityOperations ArithmeticEnvironmentInsertionLookup ArithmeticIndexBump ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax ArithmeticOperationLeaves ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportVariables ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds ArithmeticWorkerConstructionOperations ArithmeticInputReplacementSyntax.
Module ArithmeticInputReplacementLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticIndexBump.ArithmeticIndexBump ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticInputReplacementSyntax.ArithmeticInputReplacementSyntax.
Definition head_bound G P J r n E t u F s (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E t u)) (BF:derives G (Le F (range_bound P))) (BS:derives G (Le s (range_bound P))) :
 derives G (Le (query Replace [r;n;F;s;u]) (destination_bound P)).
Proof. pose proof (core_conditions G P J HM) as HC.
 eapply ArithmeticWorkerTransportSyntax.head_bound;
 [exact (replacement_cover G P HC)|exact (ArithmeticWorkerConstructionBounds.source_field G P Replace _ 0 HC HF)|
  exact (ArithmeticWorkerConstructionBounds.source_field G P Replace _ 1 HC HF)|exact BF|exact BS|
  exact (ArithmeticWorkerConstructionBounds.source_field G P Replace _ 4 HC HF)]. Defined.
Definition input_equal G P r n F t s u (HE:derives G (Eq t s)) (HF:derives G (target_call P r n F t u)) : derives G (target_call P r n F s u).
Proof. eapply ArithmeticFactTransport.transport;[|exact HF];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|split;[apply eq_reflexivity|exact tt]]]]]. Defined.
Definition sort G P J r n E a k F s (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E (unary TSort a) (unary TSort a)))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) Scope [n;unary TSort a]))
 (BF:derives G (Le F (range_bound P))) (HI:derives G (shifted P k (unary TSort a) s)) : derives G (target_call P r n F s (unary TSort a)).
Proof.
 pose proof (core_conditions G P J HM) as HC.
 eapply input_equal;[apply symmetry;exact (ArithmeticOperationLeaves.shift_sort_value G _ _ _ k a s
  (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P HC)) HI)|].
 eapply ArithmeticHereditaryConstructors.replace_sort;[exact (destination_model G P HC)| |].
 - exact (ArithmeticHereditaryNaturalityOperations.export G (transport P) Scope _ (transport_conditions G P HC) (ArithmeticWorkerConstructionOperations.export_syntax G P Scope _ HC HS)).
 - eapply head_bound;[exact HM|exact HF|exact BF|exact (ArithmeticWorkerConstructionBounds.source_field G P Replace _ 3 HC HF)].
Defined.
Definition lookup G P J k E F i j u (HM:derives G (conditions P J))
 (BK:derives G (Le k (range_bound P))) (BF:derives G (Le F (range_bound P)))
 (HI:derives G (inserted P J k E F))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 (HB:derives G (bump k i j)) : derives G
 (fact (ArithmeticHereditaryNaturalitySetup.lookup_table (transport P)) (Succ (ArithmeticHereditaryNaturalitySetup.lookup_bound (transport P))) (slot EnvGet) [F;j;u]).
Proof.
 pose proof (core_conditions G P J HM) as HC.
 pose proof (transport_conditions G P HC) as HN.
 pose proof (ArithmeticEnvironmentInsertionLookup.lookup_transport G _ _ _ _ _ _ _ _ k E F i u
  (ArithmeticHereditaryNaturalitySetup.worker_model G (transport P) HN)
  (ArithmeticHereditaryNaturalitySetup.lookup_model G (transport P) HN)
  (insert_model G P J HM) (ArithmeticHereditaryNaturalitySetup.lookup_capacity G (transport P) HN)
  BK BF HI (ArithmeticWorkerConstructionOperations.export_source G P EnvGet _ HC HG)) as HP.
 eapply or_elim;[exact HB| |].
 - eapply ArithmeticFactTransport.transport;[|eapply imp_elim;[eapply and_left;apply under;exact HP|eapply and_left;apply here]].
   split;[apply eq_reflexivity|split;[apply symmetry;eapply and_right;apply here|split;[apply eq_reflexivity|exact tt]]].
 - eapply ArithmeticFactTransport.transport;[|eapply imp_elim;[eapply and_right;apply under;exact HP|eapply and_left;apply here]].
   split;[apply eq_reflexivity|split;[apply symmetry;eapply and_right;apply here|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition at_index G P J r n E t u k F b i q (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E t u))
 (BK:derives G (Le k (range_bound P))) (BF:derives G (Le F (range_bound P))) (BT:derives G (Le (unary TVar b) (range_bound P)))
 (HI:derives G (inserted P J k E F))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 (HN:derives G (fact (ArithmeticHereditaryNaturalitySetup.completion_table (transport P)) (Succ (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))) Natural [b;q]))
 (HB:derives G (bump k i q)) : derives G (target_call P r n F (unary TVar b) u).
Proof. pose proof (core_conditions G P J HM) as HC.
 eapply ArithmeticHereditaryConstructors.replace_variable;
 [exact (destination_model G P HC)| |exact HN|exact (head_bound G P J r n E t u F (unary TVar b) HM HF BF BT)].
 eapply ArithmeticWorkerTransportVariables.export_lookup;
 [exact (transport_conditions G P HC)|exact (destination_model G P HC)|exact (lookup_cover G P HC)|exact (lookup G P J k E F i q u HM BK BF HI HG HB)].
Defined.
Definition variable G P J r n E a i u k F s (HM:derives G (conditions P J))
 (HF:derives G (source_call P r n E (unary TVar a) u))
 (HN:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) Natural [a;i]))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 (BK:derives G (Le k (range_bound P))) (BF:derives G (Le F (range_bound P))) (BS:derives G (Le s (range_bound P)))
 (HI:derives G (inserted P J k E F)) (HS:derives G (shifted P k (unary TVar a) s)) : derives G (target_call P r n F s u).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ HF) as PHF;unfold raise in PHF;rewrite source_call_rename in PHF.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ HG) as PHG;unfold raise in PHG;rewrite fact_rename in PHG.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ BK) as PBK;unfold raise in PBK;cbn [rename_formula] in PBK;rewrite range_bound_rename in PBK.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF;rewrite range_bound_rename in PBF.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula] in PBS;rewrite range_bound_rename in PBS.
 pose proof (push 2 (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) G _ HI) as PHI;unfold raise in PHI;rewrite inserted_rename in PHI.
 pose proof (core_conditions G P J HM) as HC.
 pose proof (ArithmeticShiftIndexView.variable_view G _ _ k a i s
  (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P HC))
  (ArithmeticHereditaryNaturalityOperations.export G (transport P) Natural _ (transport_conditions G P HC)
   (ArithmeticWorkerConstructionOperations.export_syntax G P Natural _ HC HN)) HS) as HV.
 unfold ArithmeticShiftIndexViewSyntax.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite target_call_rename.
 eapply input_equal;[apply symmetry;eapply and_left;apply here|].
 eapply at_index;[apply under;exact PHM|apply under;exact PHF|apply under;exact PBK|apply under;exact PBF| |
  apply under;exact PHI|apply under;exact PHG|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
 eapply left_equality;[eapply and_left;apply here|apply under;exact PBS].
Defined.
End ArithmeticInputReplacementLeaves.
Print Assumptions ArithmeticInputReplacementLeaves.sort.
Print Assumptions ArithmeticInputReplacementLeaves.variable.
