(** Original source contexts and subjects supply hidden offset witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingContext ArithmeticTypingScopes ArithmeticAuxiliaryScope
 ArithmeticWellFormedScope ArithmeticScopeCarrier ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetShiftTotality
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.
Module ArithmeticTypingOffsetCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Definition wf_scope G P n D (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Wf) [n;D])) :
  derives G (fact (scope_table P) (Succ (scope_bound P)) Context [n;D]).
Proof.
  eapply ArithmeticWellFormedScope.context_scope;[exact (source_scope_bound G P H)|exact (declaration_capacity G P H)|
    exact (source_original G P H)|exact (scope_original G P H)|exact (source_auxiliary G P H)|exact HF|].
  exact (ArithmeticTypingScopes.context_head G _ _ _ _ n D (typing_scope_capacity G P H) HF).
Defined.
Definition typed_context G P n D t A (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;t;A])) :
  derives G (fact (scope_table P) (Succ (scope_bound P)) Context [n;D]).
Proof.
  apply (wf_scope G P n D H).
  exact (ArithmeticTypingContext.typing_context G _ _ _ _ n D t A (source_auxiliary G P H) HF).
Defined.
Definition typed_subject G P n D t A (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;t;A])) :
  derives G (fact (scope_table P) (Succ (scope_bound P)) Scope [n;t]).
Proof.
  eapply ArithmeticAuxiliaryScope.typing_scope;[exact (source_scope_bound G P H)|
    exact (source_original G P H)|exact (scope_original G P H)|exact (source_auxiliary G P H)|exact HF|].
  exact (ArithmeticTypingScopes.subject_head G _ _ _ _ n D t A (typing_scope_capacity G P H) HF).
Defined.
Definition normal_subject G P n t (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Normal) [n;t])) :
  derives G (fact (scope_table P) (Succ (scope_bound P)) Scope [n;t]).
Proof.
  eapply (ArithmeticAuxiliaryScope.normal_scope _ true);[exact (source_scope_bound G P H)|
    exact (source_original G P H)|exact (scope_original G P H)|exact (source_auxiliary G P H)|exact HF|].
  eapply ArithmeticScopeCarrier.head_bound;[exact (declaration_capacity G P H)| |];apply reflects;
    first [exact (field_bound G _ _ (slot Normal) [n;t] 0 HF)|exact (field_bound G _ _ (slot Normal) [n;t] 1 HF)].
Defined.
Definition readback_scope G out P n t d u (H:derives G (conditions P))
 (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot ReadN) [n;t;d;u])) :
 derives G (fact (scope_table P) (Succ (scope_bound P)) Scope [n;ArithmeticReadbackScopeSyntax.endpoint out t u]).
Proof. exact (ArithmeticReadbackScopes.scoped G ArithmeticReadbackScopeSyntax.NormalRead out
 _ _ _ _ _ _ n t d u (readback_scope_capacity G P H)
 (source_original G P H) (scope_original G P H) (source_auxiliary G P H) HF). Defined.
Definition scoped_offset G P n k t (H:derives G (conditions P)) (HK:derives G (Le k n))
 (HF:derives G (fact (scope_table P) (Succ (scope_bound P)) Scope [n;t])) :
 derives G (ArithmeticOffsetShiftOutputSyntax.certificate (offset_bound P) (offset_table P) (amount P) n k t).
Proof.
 pose proof (substitution_conditions G P H) as MS.
 pose proof (coherence_conditions G P H) as MC.
 exact (ArithmeticOffsetShiftTotality.shift_total G
 (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))
 (ArithmeticOffsetSubstitutionSetup.source_table (substitutions P))
 (offset_bound P) (ArithmeticOffsetSubstitutionSetup.offset_syntax (substitutions P)) (offset_table P)
 (amount P) n k t (input_original G P H)
 (ArithmeticOffsetShiftCoherenceSetup.original_model G _ MC)
 (ArithmeticOffsetShiftCoherenceSetup.offset_model G _ MC)
 (ArithmeticOffsetSubstitutionSetup.offset_capacity G _ MS) (amount_input_bound G P H) HK
 (scope_input_fact G P Scope [n;t] H HF)).
Defined.
Definition subject_offset G P n D t A k (H:derives G (conditions P)) (HK:derives G (Le k n))
 (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;t;A])) :
 derives G (ArithmeticOffsetShiftOutputSyntax.certificate (offset_bound P) (offset_table P) (amount P) n k t).
Proof. exact (scoped_offset G P n k t H HK (typed_subject G P n D t A H HF)). Defined.
End ArithmeticTypingOffsetCarrier.
Print Assumptions ArithmeticTypingOffsetCarrier.wf_scope.
Print Assumptions ArithmeticTypingOffsetCarrier.typed_subject.
Print Assumptions ArithmeticTypingOffsetCarrier.readback_scope.
Print Assumptions ArithmeticTypingOffsetCarrier.subject_offset.
