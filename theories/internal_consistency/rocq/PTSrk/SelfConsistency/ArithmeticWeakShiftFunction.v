(** Two actual binary Shift views reconstruct the transported
    function-position weak step, with a common shifted argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeSquare ArithmeticScopeWeakeningSteps ArithmeticReadbackScopeSyntax
  ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticArgumentPruning ArithmeticWeakShiftFunctionValues.
Module ArithmeticWeakShiftFunction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
  ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.ArithmeticReadbackShiftSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Import ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning.ArithmeticArgumentPruning.
Definition with_input G P n k f u w g a b ff uu
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HP:derives G (one_at WeakRead P w))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;f;w;g]))
  (HS:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;u]))
  (IP:derives G (ArithmeticShiftNodeView.point AppNode (shift_table P) (Succ (shift_bound P)) k f u a ff uu))
  (HO:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary TApp g u;b]))
  (HW:derives G (Le (query WeakTarget [Succ n;a;unary SAppLeft w;b]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [Succ n;a;unary SAppLeft w;b]).
Proof.
  pose proof (ArithmeticShiftNodeView.node_view G AppNode (shift_bound P) (shift_table P) k g u b (insertion_original G P HM) HO) as HV.
  pose proof (push 2 (shift_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
  pose proof (push 2 (shift_bound P) G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 (shift_bound P) G _ HP) as PHP;unfold raise in PHP. rewrite one_rename in PHP.
  pose proof (push 2 (shift_bound P) G _ HF) as PHF;unfold raise in PHF. rewrite fact_rename in PHF;cbn [map rename_term] in PHF.
  pose proof (push 2 (shift_bound P) G _ HS) as PHS;unfold raise in PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (push 2 (shift_bound P) G _ IP) as PIP;unfold raise in PIP. rewrite ArithmeticShiftNodeView.point_rename in PIP.
  pose proof (push 2 (shift_bound P) G _ HO) as PHO;unfold raise in PHO. rewrite fact_rename in PHO;cbn [map rename_term] in PHO. rewrite binary_rename in PHO.
  pose proof (push 2 (shift_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite unary_rename in PHW.
  unfold ArithmeticShiftNodeView.result in HV;eapply eliminate;[|exact HV].
  unfold raise;rewrite fact_rename;cbn [map rename_term];rewrite unary_rename.
  eapply (ArithmeticWeakShiftFunctionValues.values_complete _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHP|apply under;exact PHF|apply under;exact PHS|apply under;exact PIP|apply here|apply under;exact PHW].
Defined.
Definition function_complete G P n k f u w g a b
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HP:derives G (one_at WeakRead P w))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;f;w;g]))
  (HS:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;u]))
  (HI:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary TApp f u;a]))
  (HO:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;binary TApp g u;b]))
  (HW:derives G (Le (query WeakTarget [Succ n;a;unary SAppLeft w;b]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [Succ n;a;unary SAppLeft w;b]).
Proof.
  pose proof (ArithmeticShiftNodeView.node_view G AppNode (shift_bound P) (shift_table P) k f u a (insertion_original G P HM) HI) as HV.
  pose proof (push 2 (shift_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
  pose proof (push 2 (shift_bound P) G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 (shift_bound P) G _ HP) as PHP;unfold raise in PHP. rewrite one_rename in PHP.
  pose proof (push 2 (shift_bound P) G _ HF) as PHF;unfold raise in PHF. rewrite fact_rename in PHF;cbn [map rename_term] in PHF.
  pose proof (push 2 (shift_bound P) G _ HS) as PHS;unfold raise in PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (push 2 (shift_bound P) G _ HI) as PHI;unfold raise in PHI. rewrite fact_rename in PHI;cbn [map rename_term] in PHI. rewrite binary_rename in PHI.
  pose proof (push 2 (shift_bound P) G _ HO) as PHO;unfold raise in PHO. rewrite fact_rename in PHO;cbn [map rename_term] in PHO. rewrite binary_rename in PHO.
  pose proof (push 2 (shift_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite unary_rename in PHW.
  unfold ArithmeticShiftNodeView.result in HV;eapply eliminate;[|exact HV].
  unfold raise;rewrite fact_rename;cbn [map rename_term];rewrite unary_rename.
  eapply (with_input _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHP|apply under;exact PHF|apply under;exact PHS|apply here|apply under;exact PHO|apply under;exact PHW].
Defined.
End ArithmeticWeakShiftFunction.
Print Assumptions ArithmeticWeakShiftFunction.function_complete.
