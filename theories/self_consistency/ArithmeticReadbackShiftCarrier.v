(** All inclusions follow from the explicit capacities. The scope and
    insertion carriers are fixed before any readback recursion begins. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticModelCarrier ArithmeticRelativeModelCarrier
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticShiftOutputScope ArithmeticShiftTotality ArithmeticShiftOutputSyntax
  ArithmeticSubstitutionTransportCarrier ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds
  ArithmeticReadbackShiftSetup ArithmeticExponentLaws ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticStructuralCallBounds.
Module ArithmeticReadbackShiftCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackShiftSetup.ArithmeticReadbackShiftSetup.
Definition source_scope_bound G P (H:derives G (conditions P)) : derives G (Le (src_bound P) (scope_bound P)).
Proof. exact (ArithmeticReadbackScopeBounds.source_capacity G _ _ _ (scope_capacity G P H)). Defined.
Definition scope_replacement_bound G P (H:derives G (conditions P)) : derives G (Le (scope_bound P) (repl_bound P)).
Proof. exact (ArithmeticSubstitutionTransportCarrier.scope_capacity G _ _ (replacement_capacity G P H)). Defined.
Definition replacement_shift_bound G P (H:derives G (conditions P)) : derives G (Le (repl_bound P) (shift_bound P)).
Proof. exact (ArithmeticSubstitutionTransportCarrier.shift_capacity G _ _ (insertion_capacity G P H)). Defined.
Definition scope_shift_bound G P (H:derives G (conditions P)) : derives G (Le (scope_bound P) (shift_bound P)).
Proof. eapply transitive;[exact (scope_replacement_bound G P H)|exact (replacement_shift_bound G P H)]. Defined.
Definition source_shift_bound G P (H:derives G (conditions P)) : derives G (Le (src_bound P) (shift_bound P)).
Proof. eapply transitive;[exact (source_scope_bound G P H)|exact (scope_shift_bound G P H)]. Defined.
Definition shift_target_bound G P (H:derives G (conditions P)) : derives G (Le (shift_bound P) (out_bound P)).
Proof. exact (ArithmeticSubstitutionTransportCarrier.target_capacity G _ _ (operation_capacity G P H)). Defined.
Definition source_target_bound G P (H:derives G (conditions P)) : derives G (Le (src_bound P) (out_bound P)).
Proof. eapply transitive;[exact (source_shift_bound G P H)|exact (shift_target_bound G P H)]. Defined.
Definition source_auxiliary_bound G P (H:derives G (conditions P)) : derives G (Le (src_bound P) (out_aux_bound P)).
Proof. eapply transitive;[apply extend_right|exact (auxiliary_capacity G P H)]. Defined.
Definition scope_shift_capacity G P (H:derives G (conditions P)) :
  derives G (Le (ArithmeticShiftEnvelopes.limit (scope_bound P)) (shift_bound P)).
Proof.
  eapply transitive;[|exact (insertion_capacity G P H)].
  unfold ArithmeticShiftEnvelopes.limit;apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.level_monotone.
  apply ArithmeticShiftEnvelopes.monotone;exact (scope_replacement_bound G P H).
Defined.
Definition old_fact G P op xs (H:derives G (conditions P)) (HF:derives G (fact (src_original P) (Succ (src_bound P)) op xs)) :
  derives G (fact (scope_table P) (Succ (scope_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_scope_bound G P H)
  (source_original G P H) (scope_original G P H) HF). Defined.
Definition old_replacement_fact G P op xs (H:derives G (conditions P)) (HF:derives G (fact (src_original P) (Succ (src_bound P)) op xs)) :
  derives G (fact (repl_table P) (Succ (repl_bound P)) op xs).
Proof.
  eapply ArithmeticModelCarrier.original_fact;[|exact (source_original G P H)|exact (replacement_original G P H)|exact HF].
  eapply transitive;[exact (source_scope_bound G P H)|exact (scope_replacement_bound G P H)].
Defined.
Definition shifted_fact G P op xs (H:derives G (conditions P)) (HF:derives G (fact (shift_table P) (Succ (shift_bound P)) op xs)) :
  derives G (fact (out_original P) (Succ (out_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (shift_target_bound G P H)
  (insertion_original G P H) (target_original G P H) HF). Defined.
Definition auxiliary_fact G P op xs (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot op) xs)) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot op) xs).
Proof. exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ op xs
  (source_auxiliary_bound G P H) (source_target_bound G P H) (source_original G P H)
  (target_original G P H) (source_auxiliary G P H) (target_auxiliary G P H) HF). Defined.
Definition old_scope G q out P n t d v (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot (operation q)) [n;t;d;v])) :
  derives G (fact (scope_table P) (Succ (scope_bound P)) Scope [n;endpoint out t v]).
Proof. exact (ArithmeticReadbackScopes.scoped G q out _ _ _ _ _ _ n t d v (scope_capacity G P H)
  (source_original G P H) (scope_original G P H) (source_auxiliary G P H) HF). Defined.
Definition new_scope G q out P n k t d v a (H:derives G (conditions P)) (HK:derives G (Le k n))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot (operation q)) [n;t;d;v]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;endpoint out t v;a])) :
  derives G (fact (out_original P) (Succ (out_bound P)) Scope [Succ n;a]).
Proof.
  apply (shifted_fact G P Scope [Succ n;a] H).
  exact (ArithmeticShiftOutputScope.output_scope G _ _ _ _ n k (endpoint out t v) a
    (scope_original G P H) (insertion_original G P H) (scope_shift_capacity G P H) HK (old_scope G q out P n t d v H HF) HS).
Defined.
Definition new_shift G q out P n k t d v (H:derives G (conditions P)) (HK:derives G (Le k n))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot (operation q)) [n;t;d;v])) :
  derives G (ArithmeticShiftOutputSyntax.certificate (shift_bound P) (shift_table P) n k (endpoint out t v)).
Proof. exact (ArithmeticShiftTotality.shift_total G _ _ _ _ n k (endpoint out t v) (scope_original G P H)
  (insertion_original G P H) (scope_shift_capacity G P H) HK (old_scope G q out P n t d v H HF)). Defined.
End ArithmeticReadbackShiftCarrier.
Print Assumptions ArithmeticReadbackShiftCarrier.new_scope.
Print Assumptions ArithmeticReadbackShiftCarrier.new_shift.
