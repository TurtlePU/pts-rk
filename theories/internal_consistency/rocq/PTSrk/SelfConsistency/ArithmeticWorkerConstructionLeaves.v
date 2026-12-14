(** Construct the original sort and variable rules in all three replacement modes.
    Source rules and finite-model guards are inputs; target success is proved. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticOperationLeaves ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportSorts ArithmeticWorkerTransportVariables ArithmeticWorkerTransportAligned ArithmeticWorkerConstructionMode ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations ArithmeticWorkerConstructionBounds.
Module ArithmeticWorkerConstructionLeaves.
Import ArithmeticWorkerConstructionMode.ArithmeticWorkerConstructionMode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionBounds.ArithmeticWorkerConstructionBounds.
Definition literal_sort G P r n E a k F (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;unary TSort a;unary TSort a]))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) Scope [n;unary TSort a]))
 (HK:derives G (Le k n)) (BF:derives G (Le F (range_bound P))) : derives G (replace_witness P r (Succ n) k F (unary TSort a) (unary TSort a)).
Proof.
 pose proof (source_field G P Replace _ 0 HM HF) as BR.
 pose proof (source_field G P Replace _ 3 HM HF) as BT.
 pose proof (successor_bound G P n HM (ArithmeticWorkerConstructionOperations.source_field G P Replace _ 1 HF)) as BN.
 assert (BK:derives G (Le k (range_bound P))) by (eapply transitive;[exact HK|exact (source_field G P Replace _ 1 HM HF)]).
 eapply ArithmeticWorkerTransportSorts.mapped_sort;
 [exact (transport_conditions G P HM)|exact (destination_model G P HM)|exact (replacement_cover G P HM)|exact (scope_query G P (Succ n) (unary TSort a) HM BN BT)|exact BR|exact BN|exact BF|exact BT|exact BK|exact (ArithmeticWorkerConstructionOperations.export_syntax G P Scope _ HM HS)].
Defined.
Definition sort G mode P r n E a k F s (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;unary TSort a;unary TSort a]))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) Scope [n;unary TSort a]))
 (HK:derives G (Le k n)) (BF:derives G (Le F (range_bound P)))
 (HI:derives G (input mode P k (unary TSort a) s)) : derives G (replace_witness P r (Succ n) k F s (unary TSort a)).
Proof.
 eapply ArithmeticWorkerTransportSyntax.input_equal;[|exact (literal_sort G P r n E a k F HM HF HS HK BF)].
 destruct mode.
 - exact HI.
 - apply symmetry;exact (ArithmeticOperationLeaves.shift_sort_value G _ _ _ k a s (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P HM)) HI).
 - apply symmetry;exact (ArithmeticOperationLeaves.shift_sort_value G _ _ _ (Succ k) a s (ArithmeticHereditaryNaturalitySetup.completion_model G (transport P) (transport_conditions G P HM)) HI).
Defined.
Definition variable G mode P r n E a i u k F s (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;unary TVar a;u]))
 (HN:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (source P)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (source P))) Natural [a;i]))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 (HK:derives G (Le k n)) (BF:derives G (Le F (range_bound P))) (BS:derives G (Le s (range_bound P)))
 (HE:derives G (relation mode P k E F)) (HI:derives G (input mode P k (unary TVar a) s)) : derives G (replace_witness P r (Succ n) k F s u).
Proof.
 pose proof (source_field G P Replace _ 0 HM HF) as BR.
 pose proof (source_field G P Replace _ 3 HM HF) as BT.
 pose proof (successor_bound G P n HM (ArithmeticWorkerConstructionOperations.source_field G P Replace _ 1 HF)) as BN.
 pose proof (ArithmeticWorkerConstructionOperations.export_syntax G P Natural _ HM HN) as PN.
 pose proof (ArithmeticWorkerConstructionOperations.export_source G P EnvGet _ HM HG) as PG.
 destruct mode.
 - eapply ArithmeticWorkerTransportSyntax.input_equal;[exact HI|].
   eapply ArithmeticWorkerTransportVariables.mapped_variable;
   [exact (transport_conditions G P HM)|exact (destination_model G P HM)|exact (lookup_cover G P HM)|exact (replacement_cover G P HM)|exact BR|exact BN|exact BF|exact BT|exact PN|exact PG|exact HE].
 - eapply ArithmeticWorkerTransportAligned.variable_at_cutoff;
   [exact (transport_conditions G P HM)|exact (destination_model G P HM)|exact (lookup_cover G P HM)|exact (replacement_cover G P HM)|exact BR|exact BN|exact BF|exact BS| |exact PN|exact PG|exact HE|exact HI].
   eapply transitive;[exact HK|exact (source_field G P Replace _ 1 HM HF)].
 - eapply ArithmeticWorkerTransportAligned.aligned_variable;
   [exact (transport_conditions G P HM)|exact (destination_model G P HM)|exact (lookup_cover G P HM)|exact (replacement_cover G P HM)|exact BR|exact BN|exact BF|exact BS| |exact PN|exact PG|exact HE|exact HI].
   eapply transitive;[apply successor_monotone;exact HK|exact BN].
Defined.
End ArithmeticWorkerConstructionLeaves.
Print Assumptions ArithmeticWorkerConstructionLeaves.sort.
Print Assumptions ArithmeticWorkerConstructionLeaves.variable.
