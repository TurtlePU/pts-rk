(** A shifted function-position weak step uses the same shifted argument
    on both endpoints, proved by original Shift functionality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeSquare ArithmeticScopeWeakeningSteps ArithmeticReadbackScopeSyntax
  ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticShiftFunctionality ArithmeticWeakReadbackConstructors
  ArithmeticReadbackShiftExternal ArithmeticReadbackShiftNodeValues.
Module ArithmeticWeakShiftFunctionValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
  ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.ArithmeticReadbackShiftSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Definition values_complete G P n k f u w g a b ff uu gg vv
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HP:derives G (one_at WeakRead P w))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;f;w;g]))
  (HS:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;u]))
  (IP:derives G (ArithmeticShiftNodeView.point AppNode (shift_table P) (Succ (shift_bound P)) k f u a ff uu))
  (OP:derives G (ArithmeticShiftNodeView.point AppNode (shift_table P) (Succ (shift_bound P)) k g u b gg vv))
  (HW:derives G (Le (query WeakTarget [Succ n;a;unary SAppLeft w;b]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [Succ n;a;unary SAppLeft w;b]).
Proof.
  assert (HE:derives G (Eq vv uu)).
  { eapply ArithmeticShiftFunctionality.shift_unique;[exact (insertion_original G P HM)|
      eapply and_right;eapply and_right;exact OP|eapply and_right;eapply and_right;exact IP]. }
  assert (HO:derives G (Eq b (binary TApp gg uu))).
  { eapply ArithmeticEquality.transitivity;[eapply and_left;exact OP|apply binary_equal;[apply eq_reflexivity|exact HE]]. }
  pose proof (and_left _ _ _ IP) as HI.
  eapply ArithmeticReadbackShiftNodeValues.values_transport;[exact HI|exact HO|].
  eapply ArithmeticWeakReadbackConstructors.function;[exact (target_auxiliary G P HM)| | |].
  - eapply (use_one _ WeakRead P);[exact HP|exact (source_shift_bound G P HM)|exact HK|exact HF|
      eapply and_left;eapply and_right;exact IP|eapply and_left;eapply and_right;exact OP].
  - eapply (ArithmeticReadbackShiftExternal.scope _ P);[exact HM|exact HK|exact HS|eapply and_right;eapply and_right;exact IP].
  - exact (ArithmeticReadbackShiftNodeValues.values_bound G WeakTarget (out_aux_bound P) (Succ n) _ a b _ _ HI HO HW).
Defined.
End ArithmeticWeakShiftFunctionValues.
Print Assumptions ArithmeticWeakShiftFunctionValues.values_complete.
