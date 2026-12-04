(** Original external guards transported into the fixed output model.
    The substitution bridge constructs the actual new Substitute fact. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticModelCarrier ArithmeticRelativeModelCarrier
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticShiftOutputScope ArithmeticShiftTotality ArithmeticShiftOutputSyntax
  ArithmeticSubstitutionTransportCarrier ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds
  ArithmeticReadbackShiftSetup ArithmeticExponentLaws ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackShiftCarrier ArithmeticSubstitutionTransport.
Module ArithmeticReadbackShiftExternal.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup.
Import ArithmeticReadbackShiftCarrier.ArithmeticReadbackShiftCarrier.
Definition scope G P n k t a (HM:derives G (conditions P)) (HK:derives G (Le k n))
  (HT:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;t]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;a])) :
  derives G (fact (out_original P) (Succ (out_bound P)) Scope [Succ n;a]).
Proof.
  apply (shifted_fact G P Scope [Succ n;a] HM).
  exact (ArithmeticShiftOutputScope.output_scope G _ _ _ _ n k t a (scope_original G P HM)
    (insertion_original G P HM) (scope_shift_capacity G P HM) HK (old_fact G P Scope [n;t] HM HT) HS).
Defined.
Definition substitute G P n j k u t v a b c (HM:derives G (conditions P))
  (HJ:derives G (Le j k)) (HK:derives G (Le k n))
  (HT:derives G (fact (src_original P) (Succ (src_bound P)) Scope [Succ n;t]))
  (HU:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;u]))
  (HF:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [j;u;t;v]))
  (HA:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;u;a]))
  (HB:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;t;b]))
  (HC:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;v;c])) :
  derives G (fact (out_original P) (Succ (out_bound P)) Substitute [j;a;b;c]).
Proof.
  exact (ArithmeticSubstitutionTransport.substitute_transport G _ _ _ _ _ _ _ _ n j k u a t v c b
    (scope_original G P HM) (replacement_original G P HM) (insertion_original G P HM) (target_original G P HM)
    (replacement_capacity G P HM) (insertion_capacity G P HM) (operation_capacity G P HM)
    HJ HK (old_fact G P Scope [Succ n;t] HM HT) (old_replacement_fact G P Scope [n;u] HM HU)
    HA (old_fact G P Substitute [j;u;t;v] HM HF) HC HB).
Defined.
End ArithmeticReadbackShiftExternal.
Print Assumptions ArithmeticReadbackShiftExternal.scope.
Print Assumptions ArithmeticReadbackShiftExternal.substitute.
