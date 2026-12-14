(** Both sort modes construct the destination worker and its shifted value. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityOperations ArithmeticHereditaryNaturalitySorts ArithmeticShiftScope ArithmeticOperationLeaves ArithmeticWorkerTransportSyntax.
Module ArithmeticWorkerTransportSorts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticWorkerTransportSyntax.ArithmeticWorkerTransportSyntax.
Definition mapped_sort G P Z V r n k F a (HM:derives G (conditions P)) (HZ:derives G (target_model P Z V))
 (CH:derives G (Le (replacement_limit P) Z)) (CS:derives G (Le (invoke Scope [Succ n;unary TSort a]) (completion_bound P)))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le (Succ n) (worker_bound P)))
 (BF:derives G (Le F (worker_bound P))) (BT:derives G (Le (unary TSort a) (worker_bound P)))
 (BK:derives G (Le k (worker_bound P)))
 (HS:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a])) :
 derives G (certificate P Z V r (Succ n) k F (unary TSort a) (unary TSort a)).
Proof.
 pose proof (ArithmeticHereditaryNaturalitySorts.sort_shift G P n a k HM BK BT HS) as HF.
 eapply introduce;[exact BT| |exact HF].
 eapply ArithmeticHereditaryConstructors.replace_sort;[exact HZ| |eapply head_bound;eassumption].
 exact (ArithmeticShiftScope.scope_shift G (completion_bound P) (completion_table P) n k (unary TSort a) (unary TSort a)
  (completion_model G P HM) (ArithmeticHereditaryNaturalityOperations.export G P Scope [n;unary TSort a] HM HS) HF CS).
Defined.
Definition aligned_sort G P Z V r n k F a s (HM:derives G (conditions P)) (HZ:derives G (target_model P Z V))
 (CH:derives G (Le (replacement_limit P) Z)) (CS:derives G (Le (invoke Scope [Succ n;unary TSort a]) (completion_bound P)))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le (Succ n) (worker_bound P)))
 (BF:derives G (Le F (worker_bound P))) (BT:derives G (Le (unary TSort a) (worker_bound P)))
 (BK:derives G (Le k (worker_bound P)))
 (HS:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;unary TSort a]))
 (HI:derives G (shifted P (Succ k) (unary TSort a) s)) :
 derives G (certificate P Z V r (Succ n) k F s (unary TSort a)).
Proof.
 eapply input_equal.
 - apply symmetry;exact (ArithmeticOperationLeaves.shift_sort_value G (completion_bound P) (completion_table P) (Succ (completion_bound P)) (Succ k) a s (completion_model G P HM) HI).
 - apply mapped_sort;assumption.
Defined.
End ArithmeticWorkerTransportSorts.
Print Assumptions ArithmeticWorkerTransportSorts.mapped_sort.
Print Assumptions ArithmeticWorkerTransportSorts.aligned_sort.
