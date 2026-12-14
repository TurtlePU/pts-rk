(** Target Wf/Typing/Normal query bounds are consequences of the original
    context and actual insertion/Shift facts, in the fixed joint carriers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticStructuralCallBounds
  ArithmeticInsertionScopeSteps ArithmeticShiftOutputScope ArithmeticNormalLookupCarrier ArithmeticNormalShift
  ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier.
Module ArithmeticTypingShiftHeads.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup
  ArithmeticTypingShiftModels.ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier.ArithmeticTypingShiftCarrier.
Definition successor_context_bound G P n D (H:derives G (conditions P))
  (HD:derives G (fact (repl_table P) (Succ (repl_bound P)) Context [n;D])) :
  derives G (Le (Succ n) (context_bound P)).
Proof. eapply transitive;[exact (ArithmeticInsertionScopeSteps.successor_length G _ _ n D HD)|exact (replacement_context_bound G P H)]. Defined.
Definition shift_field G P op xs j (H:derives G (conditions P))
  (HF:derives G (fact (shift_table P) (Succ (shift_bound P)) op xs)) :
  derives G (Le (nth j xs Zero) (context_bound P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G _ _ op xs j HF)|exact (shift_context_capacity G P H)]. Defined.
Definition wf_head G P n D k E (H:derives G (conditions P))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HD:derives G (fact (repl_table P) (Succ (repl_bound P)) Context [n;D])) :
  derives G (Le (query Wf [Succ n;E]) (out_aux_bound P)).
Proof.
  eapply transitive;[|exact (wf_capacity G P H)].
  apply pair_monotone;[apply reflexive|apply pair_monotone;[exact (successor_context_bound G P n D H HD)|]].
  apply pair_monotone;[apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 3 HI)|apply reflexive].
Defined.
Definition typing_head G P n D k E t A u B (H:derives G (conditions P))
  (HI:derives G (ArithmeticContextInsertionSyntax.insertion (insert_table P) (Succ (context_bound P)) n D k E))
  (HD:derives G (fact (repl_table P) (Succ (repl_bound P)) Context [n;D]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u]))
  (HT:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;A;B])) :
  derives G (Le (query Typing [Succ n;E;u;B]) (out_aux_bound P)).
Proof.
  eapply transitive;[|exact (typing_capacity G P H)].
  apply pair_monotone;[apply reflexive|apply pair_monotone;[exact (successor_context_bound G P n D H HD)|]].
  apply pair_monotone;[apply reflects;exact (field_bound G _ _ Context [n;D;k;E] 3 HI)|].
  apply pair_monotone;[exact (shift_field G P Shift [k;t;u] 2 H HS)|].
  apply pair_monotone;[exact (shift_field G P Shift [k;A;B] 2 H HT)|apply reflexive].
Defined.
Definition normal_head G P n k t u (H:derives G (conditions P))
  (HF:derives G (fact (repl_table P) (Succ (repl_bound P)) Scope [n;t]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u])) :
  derives G (Le (ArithmeticNormalCallBounds.both_head (Succ n) u) (out_aux_bound P)).
Proof.
  eapply ArithmeticNormalLookupCarrier.both_fields;[exact (normal_capacity G P H)| |exact (shift_field G P Shift [k;t;u] 2 H HS)].
  eapply transitive;[exact (ArithmeticShiftOutputScope.successor_length G _ _ n t HF)|exact (replacement_context_bound G P H)].
Defined.
Definition normal_preserved G P n k t u (H:derives G (conditions P)) (HK:derives G (Le k n))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Normal) [n;t]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u])) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot Normal) [Succ n;u]).
Proof.
  pose proof (normal_subject G P n t H HF) as HC.
  pose proof (shifted_scope G P n k t u H HK HC HS) as HV.
  eapply (ArithmeticNormalShift.normal_shift _ true);[exact (target_original G P H)|exact (target_auxiliary G P H)|
    exact (auxiliary_fact G P Normal [n;t] H HF)|exact (shifted_fact G P Shift _ H HS)| |exact (normal_head G P n k t u H HC HS)].
  eapply transitive;[apply reflects;eapply and_left;exact HV|exact (shift_target_bound G P H)].
Defined.
End ArithmeticTypingShiftHeads.
Print Assumptions ArithmeticTypingShiftHeads.wf_head.
Print Assumptions ArithmeticTypingShiftHeads.typing_head.
Print Assumptions ArithmeticTypingShiftHeads.normal_preserved.
