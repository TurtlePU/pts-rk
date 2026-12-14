(** Original Shift preserves each neutral head and constructs the destination
    Apply rule. The bounded result is recovered from the original source code. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryConstructors ArithmeticHereditaryNaturalitySetup ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticConstructorInversion ArithmeticWorkerTransportSyntax ArithmeticPolynomialWorkerOutput ArithmeticWorkerTransportResults.
Module ArithmeticPolynomialWorkerNeutral.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornProofs.ArithmeticHornProofs ArithmeticWorkerTransportSyntax.ArithmeticWorkerTransportSyntax ArithmeticPolynomialWorkerOutput.ArithmeticPolynomialWorkerOutput ArithmeticWorkerTransportResults.ArithmeticWorkerTransportResults.
Inductive kind:=SortHead|VariableHead|ProductHead|ApplicationHead.
Definition kind_tag q:=match q with SortHead=>TSort|VariableHead=>TVar|ProductHead=>TPi|ApplicationHead=>TApp end.
Definition head_term q a b:=match q with SortHead=>unary TSort a|VariableHead=>unary TVar a|ProductHead=>binary TPi a b|ApplicationHead=>binary TApp a b end.
Definition shape_rule G P Z V q r n a b u (HM:derives G (target_model P Z V))
 (HC:derives G (Le (query Apply [r;n;head_term q a b;u;binary TApp (head_term q a b) u]) Z)) :
 derives G (fact V (Succ Z) (slot Apply) [r;n;head_term q a b;u;binary TApp (head_term q a b) u]).
Proof. destruct q;cbn [head_term] in *;
 [eapply ArithmeticHereditaryConstructors.apply_sort|eapply ArithmeticHereditaryConstructors.apply_variable|eapply ArithmeticHereditaryConstructors.apply_product|eapply ArithmeticHereditaryConstructors.apply_application];first [exact HM|exact HC]. Defined.
Definition branch_value G P Z V q cl args a b r n k f g z
 (EH:head cl=invoke Shift args) (EO:nth 2 args Zero=head_term q a b)
 (HZ:derives G (target_model P Z V))
 (HW:derives G (Le (query Apply [r;n;g;z;binary TApp g z]) Z)) :
 ArithmeticHornCases.branch cl G (completion_bound P) (completion_table P) (Succ (completion_bound P))
 (invoke Shift [k;unary (kind_tag q) f;g]) (fact V (Succ Z) (slot Apply) [r;n;g;z;binary TApp g z]).
Proof.
 set (l:=local_count cl).
 pose proof (push l (completion_bound P) G _ HZ) as PZ;unfold raise in PZ;rewrite target_model_rename in PZ.
 pose proof (push l (completion_bound P) G _ HW) as PW;unfold raise in PW;cbn [rename_formula] in PW;unfold query in PW;rewrite invoke_rename in PW;cbn [map] in PW;rewrite binary_rename in PW.
 unfold ArithmeticHornCases.branch;fold l;unfold raise;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
 match goal with |-derives ?C _=>pose proof (ArithmeticClauseArguments.argument C cl (completion_table P) (Succ (completion_bound P)) Shift args [k;unary (kind_tag q) f;g] 2 EH (here _ _)) as HE end.
 rewrite EO in HE;cbn [nth] in HE;fold l in HE.
 eapply (transport _ _ _ _ [up l r;up l n;head_term q a b;up l z;binary TApp (head_term q a b) (up l z)]).
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|split;[apply eq_reflexivity|split;[apply binary_equal;[exact HE|apply eq_reflexivity]|exact tt]]]]].
 - eapply shape_rule;[apply under;exact PZ|].
   eapply left_equality;[|apply under;exact PW].
   apply call_equal;split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HE|split;[apply eq_reflexivity|split;[apply binary_equal;[apply symmetry;exact HE|apply eq_reflexivity]|exact tt]]]]].
Defined.
Definition worker G P Z V q r n k f g z (HM:derives G (conditions P)) (HZ:derives G (target_model P Z V))
 (HS:derives G (shifted P k (unary (kind_tag q) f) g))
 (HW:derives G (Le (query Apply [r;n;g;z;binary TApp g z]) Z)) :
 derives G (fact V (Succ Z) (slot Apply) [r;n;g;z;binary TApp g z]).
Proof.
 eapply ArithmeticHornCases.run;[|exact (ArithmeticConstructorInversion.shift_invert G (kind_tag q) (completion_bound P) (completion_table P) (Succ (completion_bound P)) k f g (completion_model G P HM) HS)].
 destruct q;cbn [kind_tag ArithmeticConstructorInversion.shift_cases];repeat split;try exact tt.
 - eapply (branch_value _ P Z V SortHead _ [Var 0;unary TSort (Var 1);unary TSort (Var 1)] (Var 1) Zero);[reflexivity|reflexivity|exact HZ|exact HW].
 - eapply (branch_value _ P Z V VariableHead _ [Var 0;unary TVar (Var 1);unary TVar (Var 1)] (Var 1) Zero);[reflexivity|reflexivity|exact HZ|exact HW].
 - eapply (branch_value _ P Z V VariableHead _ [Var 0;unary TVar (Var 1);unary TVar (Var 3)] (Var 3) Zero);[reflexivity|reflexivity|exact HZ|exact HW].
 - eapply (branch_value _ P Z V ProductHead _ [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4)] (Var 3) (Var 4));[reflexivity|reflexivity|exact HZ|exact HW].
 - eapply (branch_value _ P Z V ApplicationHead _ [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4)] (Var 3) (Var 4));[reflexivity|reflexivity|exact HZ|exact HW].
Defined.
Definition construct G P B0 R0 Z V q r n k f u g z (HM:derives G (conditions P))
 (MR:derives G (ArithmeticCheckerFacts.model B0 R0 (Succ B0))) (HZ:derives G (target_model P Z V))
 (CA:derives G (Le (application_limit P) Z)) (CC:derives G (Le (composite_query P) (completion_bound P)))
 (HC:derives G (Le (shift_limit B0) (completion_bound P))) (BW:derives G (Le (output_limit B0) (worker_bound P)))
 (HK:derives G (Le k n)) (HF:derives G (shifted P k (unary (kind_tag q) f) g)) (HU:derives G (shifted P k u z))
 (HS:derives G (fact R0 (Succ B0) Scope [n;binary TApp (unary (kind_tag q) f) u]))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le (Succ n) (worker_bound P)))
 (BG:derives G (Le g (worker_bound P))) (BZ:derives G (Le z (worker_bound P))) :
 derives G (application P Z V r (Succ n) g z k (binary TApp (unary (kind_tag q) f) u)).
Proof.
 pose proof (composite_shift G P B0 R0 AppNode n k (unary (kind_tag q) f) u g z HM CC BW HK HS BG BZ HF HU) as SH.
 pose proof (output_bound G P B0 R0 n k _ _ HM MR HC BW HK HS SH) as BO.
 eapply ArithmeticWorkerTransportResults.introduce;[exact BO| |exact SH].
 eapply worker;[exact HM|exact HZ|exact HF|eapply application_head;eassumption].
Defined.
End ArithmeticPolynomialWorkerNeutral.
Print Assumptions ArithmeticPolynomialWorkerNeutral.worker.
Print Assumptions ArithmeticPolynomialWorkerNeutral.construct.
