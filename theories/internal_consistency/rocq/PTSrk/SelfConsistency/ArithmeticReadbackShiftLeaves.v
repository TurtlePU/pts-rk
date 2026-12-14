(** Inserted readback leaves retain their original sort/variable
    certificate. The actual new variable code is recovered from Shift. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeSquare ArithmeticScopeWeakeningSteps ArithmeticReadbackScopeSyntax
  ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticOperationLeaves ArithmeticShiftVariableShape ArithmeticReadbackShiftNodeValues.
Module ArithmeticReadbackShiftLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
  ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.ArithmeticReadbackShiftSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Import ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition leaf_value G variable P n x y c (HM:derives G (conditions P))
  (HN:derives G (fact (out_original P) (Succ (out_bound P)) Scope [n;x]))
  (HX:derives G (Eq x (unary (ArithmeticReadbackConstructors.leaf_tag variable) c)))
  (HE:derives G (Eq x y))
  (HB:derives G (Le (query ReadA [n;x;atom (ArithmeticReadbackConstructors.leaf_tag variable);y]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot ReadA)
    [n;x;atom (ArithmeticReadbackConstructors.leaf_tag variable);y]).
Proof.
  assert (HY:derives G (Eq y (unary (ArithmeticReadbackConstructors.leaf_tag variable) c))) by
    (eapply ArithmeticEquality.transitivity;[apply symmetry;exact HE|exact HX]).
  eapply ArithmeticReadbackShiftNodeValues.values_transport;[exact HX|exact HY|].
  eapply (ArithmeticReadbackConstructors.leaf _ variable);[exact (target_auxiliary G P HM)| |].
  - eapply two_equal;[apply eq_reflexivity|exact HX|exact HN].
  - exact (ArithmeticReadbackShiftNodeValues.values_bound G ReadA (out_aux_bound P) n _ x y _ _ HX HY HB).
Defined.
Definition sort G P n k a x y (HM:derives G (conditions P))
  (HN:derives G (fact (out_original P) (Succ (out_bound P)) Scope [n;x]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;unary TSort a;x]))
  (HE:derives G (Eq x y))
  (HB:derives G (Le (query ReadA [n;x;atom TSort;y]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot ReadA) [n;x;atom TSort;y]).
Proof.
  eapply (leaf_value _ false);[exact HM|exact HN| |exact HE|exact HB].
  exact (ArithmeticOperationLeaves.shift_sort_value G _ _ _ k a x (insertion_original G P HM) HS).
Defined.
Definition variable G P n k a x y (HM:derives G (conditions P))
  (HN:derives G (fact (out_original P) (Succ (out_bound P)) Scope [n;x]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;unary TVar a;x]))
  (HE:derives G (Eq x y))
  (HB:derives G (Le (query ReadA [n;x;atom TVar;y]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot ReadA) [n;x;atom TVar;y]).
Proof.
  pose proof (ArithmeticShiftVariableShape.variable_view G _ _ k a x (insertion_original G P HM) HS) as HV.
  pose proof (push 1 (shift_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
  pose proof (push 1 (shift_bound P) G _ HN) as PN;unfold raise in PN;rewrite fact_rename in PN;cbn [map] in PN.
  pose proof (push 1 (shift_bound P) G _ HE) as PE.
  pose proof (push 1 (shift_bound P) G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;unfold query in PB;rewrite invoke_rename in PB;cbn [map] in PB.
  unfold ArithmeticShiftVariableShape.result in HV;eapply eliminate;[|exact HV].
  unfold raise;rewrite fact_rename;cbn [map].
  eapply (leaf_value _ true (up_parameters 1 P));[apply under;exact PM|apply under;exact PN|apply here|apply under;exact PE|apply under;exact PB].
Defined.
End ArithmeticReadbackShiftLeaves.
Print Assumptions ArithmeticReadbackShiftLeaves.sort.
Print Assumptions ArithmeticReadbackShiftLeaves.variable.
