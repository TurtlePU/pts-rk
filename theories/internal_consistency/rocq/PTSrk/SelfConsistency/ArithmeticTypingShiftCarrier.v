(** Original context and subject scope supply every hidden insertion
    witness needed by the joint typing proof. No type-normalization model is
    required to construct these actual bounded Shift witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticModelCarrier
  ArithmeticReadbackShiftCarrier ArithmeticTypingContext ArithmeticTypingScopes ArithmeticAuxiliaryScope ArithmeticWellFormedScope
  ArithmeticShiftOutputSyntax ArithmeticShiftTotality ArithmeticShiftOutputScope ArithmeticTypingShiftSetup ArithmeticTypingShiftModels.
Module ArithmeticTypingShiftCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup ArithmeticTypingShiftModels.ArithmeticTypingShiftModels.
Definition source_replacement_bound G P (H:derives G (conditions P)) :
  derives G (Le (src_bound P) (repl_bound P)).
Proof. exact (ArithmeticTypingScopes.source_bound G _ _ _ (typing_scope_capacity G P H)). Defined.
Definition replacement_shift_bound G P (H:derives G (conditions P)) :
  derives G (Le (repl_bound P) (shift_bound P)).
Proof. exact (ArithmeticReadbackShiftCarrier.replacement_shift_bound G (readback_parameters P) (readback_conditions G P H)). Defined.
Definition replacement_context_bound G P (H:derives G (conditions P)) :
  derives G (Le (repl_bound P) (context_bound P)).
Proof. eapply transitive;[exact (replacement_shift_bound G P H)|exact (shift_context_capacity G P H)]. Defined.
Definition source_target_bound G P (H:derives G (conditions P)) :
  derives G (Le (src_bound P) (out_bound P)).
Proof. exact (ArithmeticReadbackShiftCarrier.source_target_bound G (readback_parameters P) (readback_conditions G P H)). Defined.
Definition source_auxiliary_bound G P (H:derives G (conditions P)) :
  derives G (Le (src_bound P) (out_aux_bound P)).
Proof. exact (ArithmeticReadbackShiftCarrier.source_auxiliary_bound G (readback_parameters P) (readback_conditions G P H)). Defined.
Definition shift_target_bound G P (H:derives G (conditions P)) :
  derives G (Le (shift_bound P) (out_bound P)).
Proof. exact (ArithmeticReadbackShiftCarrier.shift_target_bound G (readback_parameters P) (readback_conditions G P H)). Defined.
Definition old_fact G P op xs (H:derives G (conditions P))
  (HF:derives G (fact (src_original P) (Succ (src_bound P)) op xs)) :
  derives G (fact (out_original P) (Succ (out_bound P)) op xs).
Proof. exact (ArithmeticModelCarrier.original_fact G _ _ _ _ op xs (source_target_bound G P H)
  (source_original G P H) (target_original G P H) HF). Defined.
Definition old_replacement_fact G P op xs (H:derives G (conditions P))
  (HF:derives G (fact (src_original P) (Succ (src_bound P)) op xs)) :
  derives G (fact (repl_table P) (Succ (repl_bound P)) op xs).
Proof. exact (ArithmeticReadbackShiftCarrier.old_replacement_fact G (readback_parameters P) op xs (readback_conditions G P H) HF). Defined.
Definition shifted_fact G P op xs (H:derives G (conditions P))
  (HF:derives G (fact (shift_table P) (Succ (shift_bound P)) op xs)) :
  derives G (fact (out_original P) (Succ (out_bound P)) op xs).
Proof. exact (ArithmeticReadbackShiftCarrier.shifted_fact G (readback_parameters P) op xs (readback_conditions G P H) HF). Defined.
Definition auxiliary_fact G P op xs (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot op) xs)) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot op) xs).
Proof. exact (ArithmeticReadbackShiftCarrier.auxiliary_fact G (readback_parameters P) op xs (readback_conditions G P H) HF). Defined.
Definition declaration_capacity G P (H:derives G (conditions P)) :
  derives G (Le (ArithmeticScopeCarrier.scope_limit (src_bound P)) (repl_bound P)).
Proof. exact (ArithmeticTypingScopes.declaration_capacity G _ _ _ (typing_scope_capacity G P H)). Defined.
Definition wf_scope G P n D (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Wf) [n;D])) :
  derives G (fact (repl_table P) (Succ (repl_bound P)) Context [n;D]).
Proof.
  eapply ArithmeticWellFormedScope.context_scope;[exact (source_replacement_bound G P H)|exact (declaration_capacity G P H)|
    exact (source_original G P H)|exact (replacement_original G P H)|exact (source_auxiliary G P H)|exact HF|].
  exact (ArithmeticTypingScopes.context_head G _ _ _ _ n D (typing_scope_capacity G P H) HF).
Defined.
Definition typed_context G P n D t A (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;t;A])) :
  derives G (fact (repl_table P) (Succ (repl_bound P)) Context [n;D]).
Proof.
  apply (wf_scope G P n D H).
  exact (ArithmeticTypingContext.typing_context G _ _ _ _ n D t A (source_auxiliary G P H) HF).
Defined.
Definition typed_subject G P n D t A (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;t;A])) :
  derives G (fact (repl_table P) (Succ (repl_bound P)) Scope [n;t]).
Proof.
  eapply ArithmeticAuxiliaryScope.typing_scope;[exact (source_replacement_bound G P H)|
    exact (source_original G P H)|exact (replacement_original G P H)|exact (source_auxiliary G P H)|exact HF|].
  exact (ArithmeticTypingScopes.subject_head G _ _ _ _ n D t A (typing_scope_capacity G P H) HF).
Defined.
Definition normal_subject G P n t (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Normal) [n;t])) :
  derives G (fact (repl_table P) (Succ (repl_bound P)) Scope [n;t]).
Proof.
  eapply (ArithmeticAuxiliaryScope.normal_scope _ true);[exact (source_replacement_bound G P H)|
    exact (source_original G P H)|exact (replacement_original G P H)|exact (source_auxiliary G P H)|exact HF|].
  eapply ArithmeticScopeCarrier.head_bound;[exact (declaration_capacity G P H)| |];apply reflects;
    first [exact (field_bound G _ _ (slot Normal) [n;t] 0 HF)|exact (field_bound G _ _ (slot Normal) [n;t] 1 HF)].
Defined.
Definition subject_shift G P n D t A k (H:derives G (conditions P)) (HK:derives G (Le k n))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;t;A])) :
  derives G (ArithmeticShiftOutputSyntax.certificate (shift_bound P) (shift_table P) n k t).
Proof.
  exact (ArithmeticShiftTotality.shift_total G _ _ _ _ n k t (replacement_original G P H)
    (shift_original G P H) (replacement_shift_capacity G P H) HK (typed_subject G P n D t A H HF)).
Defined.
Definition shifted_scope G P n k t u (H:derives G (conditions P)) (HK:derives G (Le k n))
  (HF:derives G (fact (repl_table P) (Succ (repl_bound P)) Scope [n;t]))
  (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;t;u])) :
  derives G (fact (shift_table P) (Succ (shift_bound P)) Scope [Succ n;u]).
Proof.
  exact (ArithmeticShiftOutputScope.output_scope G _ _ _ _ n k t u (replacement_original G P H)
    (shift_original G P H) (replacement_shift_capacity G P H) HK HF HS).
Defined.
End ArithmeticTypingShiftCarrier.
Print Assumptions ArithmeticTypingShiftCarrier.wf_scope.
Print Assumptions ArithmeticTypingShiftCarrier.typed_context.
Print Assumptions ArithmeticTypingShiftCarrier.typed_subject.
Print Assumptions ArithmeticTypingShiftCarrier.subject_shift.
