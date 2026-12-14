(** Literal binary readback branches close by induction on the two
    original child certificates, with their inserted children supplied by Shift. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeSquare ArithmeticScopeWeakeningSteps ArithmeticReadbackScopeSyntax
  ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackShiftNodes.
Module ArithmeticReadbackShiftNodeSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
  ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.ArithmeticReadbackShiftSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition node_step G q P n k t d v a b (HM:derives G (conditions P))
  (HP:derives G (before (property P) d)) (HK:derives G (Le k n))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b]))
  (HW:derives G (Le (query (ArithmeticReadbackFunctionSyntax.op (normal q)) [Succ n;a;d;b]) (out_aux_bound P))) :
  branch (clause q) G (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
    (query (ArithmeticReadbackFunctionSyntax.op (normal q)) [n;t;d;v])
    (fact (out_aux P) (Succ (out_aux_bound P)) (slot (ArithmeticReadbackFunctionSyntax.op (normal q))) [Succ n;a;d;b]).
Proof.
  pose proof (push 7 (src_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 7 (src_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 7 (src_bound P) G _ HK) as PK.
  pose proof (push 7 (src_bound P) G _ HA) as PA;unfold raise in PA;rewrite fact_rename in PA;cbn [map] in PA.
  pose proof (push 7 (src_bound P) G _ HB) as PB;unfold raise in PB;rewrite fact_rename in PB;cbn [map] in PB.
  pose proof (push 7 (src_bound P) G _ HW) as PW;unfold raise in PW;cbn [rename_formula] in PW;unfold query in PW;rewrite invoke_rename in PW;cbn [map rename_term] in PW.
  unfold branch;rewrite local_size;unfold raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause q) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot (ArithmeticReadbackFunctionSyntax.op (normal q))) (arguments q) [n;t;d;v] 0 (head_exact q) (here _ _)) as Hscope;
    pose proof (argument C (clause q) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot (ArithmeticReadbackFunctionSyntax.op (normal q))) (arguments q) [n;t;d;v] 1 (head_exact q) (here _ _)) as HI;
    pose proof (argument C (clause q) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot (ArithmeticReadbackFunctionSyntax.op (normal q))) (arguments q) [n;t;d;v] 2 (head_exact q) (here _ _)) as HC;
    pose proof (argument C (clause q) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot (ArithmeticReadbackFunctionSyntax.op (normal q))) (arguments q) [n;t;d;v] 3 (head_exact q) (here _ _)) as HO;
    pose proof (first_premise C q (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query (ArithmeticReadbackFunctionSyntax.op (normal q)) [n;t;d;v]) (here _ _)) as F1;
    pose proof (second_premise C q (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query (ArithmeticReadbackFunctionSyntax.op (normal q)) [n;t;d;v]) (here _ _)) as F2
  end.
  cbn [arguments nth] in Hscope,HI,HC,HO;rewrite local_size in Hscope,HI,HC,HO.
  eapply (transport _ _ _ _ [Succ (Var 0);up 7 a;binary (certificate_tag q) (Var 3) (Var 4);up 7 b]).
  - split;[apply successor;exact Hscope|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]].
  - eapply (ArithmeticReadbackShiftNodes.node_complete _ q (up_parameters 7 P)).
    + apply under;exact PM.
    + eapply right_equality;[apply symmetry;exact Hscope|apply under;exact PK].
    + eapply prior_one;[apply under;exact PP|eapply right_equality;[exact HC|apply first_bound]].
    + eapply prior_one;[apply under;exact PP|eapply right_equality;[exact HC|apply second_bound]].
    + exact F1.
    + exact F2.
    + eapply transport;[|apply under;exact PA].
      split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]].
    + eapply transport;[|apply under;exact PB].
      split;[apply eq_reflexivity|split;[apply symmetry;exact HO|split;[apply eq_reflexivity|exact tt]]].
    + eapply left_equality;[apply symmetry;apply call_equal|apply under;exact PW].
      split;[apply successor;exact Hscope|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticReadbackShiftNodeSteps.
Print Assumptions ArithmeticReadbackShiftNodeSteps.node_step.
