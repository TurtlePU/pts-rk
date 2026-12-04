(** Literal readback leaves preserve their certificate after insertion;
    Shift functionality identifies the two supplied inserted endpoints. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeSquare ArithmeticScopeWeakeningSteps ArithmeticReadbackScopeSyntax
  ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticReadbackLeafSteps
  ArithmeticShiftFunctionality ArithmeticReadbackShiftLeaves.
Module ArithmeticReadbackShiftLeafSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
  ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.ArithmeticReadbackShiftSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Import ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
  ArithmeticReadbackLeafSteps.ArithmeticReadbackLeafSteps.
Definition leaf_step G variable P n k t d v a b (HM:derives G (conditions P))
  (HN:derives G (fact (out_original P) (Succ (out_bound P)) Scope [Succ n;a]))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a]))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b]))
  (HW:derives G (Le (query ReadA [Succ n;a;d;b]) (out_aux_bound P))) :
  branch (clause variable) G (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
    (query ReadA [n;t;d;v]) (fact (out_aux P) (Succ (out_aux_bound P)) (slot ReadA) [Succ n;a;d;b]).
Proof.
  pose proof (push 2 (src_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 2 (src_bound P) G _ HN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map rename_term] in PN.
  pose proof (push 2 (src_bound P) G _ HA) as PA;unfold raise in PA;rewrite fact_rename in PA;cbn [map] in PA.
  pose proof (push 2 (src_bound P) G _ HB) as PB;unfold raise in PB;rewrite fact_rename in PB;cbn [map] in PB.
  pose proof (push 2 (src_bound P) G _ HW) as PW;unfold raise in PW;cbn [rename_formula] in PW;unfold query in PW;rewrite invoke_rename in PW;cbn [map rename_term] in PW.
  unfold branch;rewrite local_size;unfold raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>
    pose proof (argument C (clause variable) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot ReadA) (arguments variable) [n;t;d;v] 1 (head_exact variable) (here _ _)) as HI;
    pose proof (argument C (clause variable) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot ReadA) (arguments variable) [n;t;d;v] 2 (head_exact variable) (here _ _)) as HC;
    pose proof (argument C (clause variable) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot ReadA) (arguments variable) [n;t;d;v] 3 (head_exact variable) (here _ _)) as HO
  end.
  cbn [arguments nth] in HI,HC,HO;rewrite local_size in HI,HC,HO.
  match goal with |-derives ?C _=>
    assert (HX:derives C (fact (up 2 (shift_table P)) (Succ (up 2 (shift_bound P))) Shift
      [up 2 k;unary (tag variable) (Var 1);up 2 a])) by
      (eapply transport;[|apply under;exact PA];split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]);
    assert (HY:derives C (fact (up 2 (shift_table P)) (Succ (up 2 (shift_bound P))) Shift
      [up 2 k;unary (tag variable) (Var 1);up 2 b])) by
      (eapply transport;[|apply under;exact PB];split;[apply eq_reflexivity|split;[apply symmetry;exact HO|split;[apply eq_reflexivity|exact tt]]]);
    assert (HE:derives C (Eq (up 2 a) (up 2 b))) by
      (eapply ArithmeticShiftFunctionality.shift_unique;[exact (insertion_original C (up_parameters 2 P) (under _ _ _ PM))|exact HX|exact HY]);
    assert (Hroot:derives C (Le (query ReadA [Succ (up 2 n);up 2 a;atom (tag variable);up 2 b]) (up 2 (out_aux_bound P))))
  end.
  { eapply left_equality;[apply symmetry;apply call_equal|apply under;exact PW].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]]. }
  eapply (transport _ _ _ _ [Succ (up 2 n);up 2 a;atom (tag variable);up 2 b]).
  - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]].
  - destruct variable;cbn [tag] in HX,Hroot |- *.
    + eapply (ArithmeticReadbackShiftLeaves.variable _ (up_parameters 2 P));[apply under;exact PM|apply under;exact PN|exact HX|exact HE|exact Hroot].
    + eapply (ArithmeticReadbackShiftLeaves.sort _ (up_parameters 2 P));[apply under;exact PM|apply under;exact PN|exact HX|exact HE|exact Hroot].
Defined.
End ArithmeticReadbackShiftLeafSteps.
Print Assumptions ArithmeticReadbackShiftLeafSteps.leaf_step.
