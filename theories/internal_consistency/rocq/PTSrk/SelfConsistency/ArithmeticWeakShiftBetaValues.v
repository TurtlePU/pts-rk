(** Shifted beta reduction satisfies every original external guard:
    annotated input scope, replacement scope, constructed substitution and output
    scope. Discarded certificate shapes are carried to the target model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticBinaryConstructors ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases ArithmeticReadbackConstructors
  ArithmeticShiftNodeView ArithmeticShiftNodeSquare ArithmeticScopeWeakeningSteps ArithmeticReadbackScopeSyntax
  ArithmeticReadbackShiftSetup ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions ArithmeticWeakReadbackConstructors ArithmeticReadbackShiftExternal ArithmeticReadbackShiftNodeValues.
Module ArithmeticWeakShiftBetaValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup
  ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier ArithmeticReadbackShiftSyntax.ArithmeticReadbackShiftSyntax
  ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Import ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition values_complete G P n k ann body arg da du v a b f u aa bb
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [da]))
  (HE:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [du]))
  (HA:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;ann]))
  (HB:derives G (fact (src_original P) (Succ (src_bound P)) Scope [Succ n;body]))
  (HC:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;arg]))
  (HS:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;arg;body;v]))
  (HV:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;v]))
  (HY:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;b]))
  (IP:derives G (ArithmeticShiftNodeView.point AppNode (shift_table P) (Succ (shift_bound P)) k (binary TLam ann body) arg a f u))
  (LP:derives G (ArithmeticShiftNodeView.point LamNode (shift_table P) (Succ (shift_bound P)) k ann body f aa bb))
  (HW:derives G (Le (query WeakTarget [Succ n;a;binary SContract da du;b]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [Succ n;a;binary SContract da du;b]).
Proof.
  assert (HX:derives G (Eq a (binary TApp (binary TLam aa bb) u))).
  { eapply ArithmeticEquality.transitivity;[eapply and_left;exact IP|apply binary_equal;[eapply and_left;exact LP|apply eq_reflexivity]]. }
  eapply ArithmeticReadbackShiftNodeValues.values_transport;[exact HX|apply eq_reflexivity|].
  eapply ArithmeticWeakReadbackConstructors.beta;[exact (target_auxiliary G P HM)| | | | | | | |].
  - exact (auxiliary_fact G P NShape [da] HM HD).
  - exact (auxiliary_fact G P NShape [du] HM HE).
  - eapply (ArithmeticReadbackShiftExternal.scope _ P);[exact HM|exact HK|exact HA|eapply and_left;eapply and_right;exact LP].
  - eapply (ArithmeticReadbackShiftExternal.scope _ P);[exact HM|apply successor_monotone;exact HK|exact HB|eapply and_right;eapply and_right;exact LP].
  - eapply (ArithmeticReadbackShiftExternal.scope _ P);[exact HM|exact HK|exact HC|eapply and_right;eapply and_right;exact IP].
  - eapply (ArithmeticReadbackShiftExternal.substitute _ P);[exact HM|apply zero|exact HK|exact HB|exact HC|exact HS|
      eapply and_right;eapply and_right;exact IP|eapply and_right;eapply and_right;exact LP|exact HY].
  - exact (ArithmeticReadbackShiftExternal.scope G P n k v b HM HK HV HY).
  - exact (ArithmeticReadbackShiftNodeValues.values_bound G WeakTarget (out_aux_bound P) (Succ n) _ a b _ b HX (eq_reflexivity G b) HW).
Defined.
End ArithmeticWeakShiftBetaValues.
Print Assumptions ArithmeticWeakShiftBetaValues.values_complete.
