(** Hidden classifier, product and application-substitution operations are
    constructed from original premises. The extra lookup-scope model also
    supplies the replacement scope required by original substitution transport. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticModelCarrier
  ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticShiftConstructors ArithmeticShiftTotality ArithmeticTypingNormalCarrier
  ArithmeticSubstitutionTransport ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier.
Module ArithmeticTypingShiftOperations.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import StructuralCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup
  ArithmeticTypingShiftModels.ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier.ArithmeticTypingShiftCarrier.
Definition old_shift_fact G P op xs (H:derives G (conditions P))
  (HF:derives G (fact (src_original P) (Succ (src_bound P)) op xs)) :
  derives G (fact (shift_table P) (Succ (shift_bound P)) op xs).
Proof.
  eapply ArithmeticModelCarrier.original_fact;[|exact (source_original G P H)|exact (shift_original G P H)|exact HF].
  eapply transitive;[exact (source_replacement_bound G P H)|exact (replacement_shift_bound G P H)].
Defined.
Definition classifier_shift G P k a v (H:derives G (conditions P))
  (HK:derives G (Le k (repl_bound P))) (HA:derives G (Le (unary TSort a) (repl_bound P)))
  (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;v])) :
  derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;unary TSort a;unary TSort a]).
Proof.
  eapply (ArithmeticShiftConstructors.copy _ false);[exact (shift_original G P H)|exact (old_shift_fact G P Natural _ H HN)|apply eq_reflexivity|].
  eapply transitive;[apply ArithmeticShiftEnvelopes.call_bound;[exact HK|exact HA|apply ArithmeticShiftEnvelopes.field_envelope;exact HA]|exact (replacement_shift_capacity G P H)].
Defined.
Definition product_scope G P n D f A B a b (H:derives G (conditions P))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;f;binary TPi A B]))
  (HA:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HB:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b])) :
  derives G (fact (repl_table P) (Succ (repl_bound P)) Scope [n;binary TPi A B]).
Proof.
  eapply (ArithmeticScopeConstructors.node _ PiNode);[exact (replacement_original G P H)|
    exact (typed_subject G P n D A (unary TSort a) H HA)|
    exact (typed_subject G P (Succ n) (binary GExtend D A) B (unary TSort b) H HB)|].
  exact (ArithmeticTypingNormalCarrier.scope_head G _ _ _ _ n D f (binary TPi A B) (typing_scope_capacity G P H) HF).
Defined.
Definition product_shift G P n D f A B a b k (H:derives G (conditions P)) (HK:derives G (Le k n))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;f;binary TPi A B]))
  (HA:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [n;D;A;unary TSort a]))
  (HB:derives G (fact (src_aux P) (Succ (src_bound P)) (slot Typing) [Succ n;binary GExtend D A;B;unary TSort b])) :
  derives G (ArithmeticShiftOutputSyntax.ArithmeticShiftOutputSyntax.certificate (shift_bound P) (shift_table P) n k (binary TPi A B)).
Proof.
  exact (ArithmeticShiftTotality.shift_total G _ _ _ _ n k (binary TPi A B) (replacement_original G P H)
    (shift_original G P H) (replacement_shift_capacity G P H) HK (product_scope G P n D f A B a b H HF HA HB)).
Defined.
Definition application_substitution G P n k U B s U' B' s' (H:derives G (conditions P)) (HK:derives G (Le k n))
  (HB:derives G (fact (repl_table P) (Succ (repl_bound P)) Scope [Succ n;B]))
  (HU:derives G (fact (repl_table P) (Succ (repl_bound P)) Scope [n;U]))
  (HO:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;U;B;s]))
  (HU':derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;U;U']))
  (HB':derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Succ k;B;B']))
  (HS':derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [k;s;s'])) :
  derives G (fact (out_original P) (Succ (out_bound P)) Substitute [Zero;U';B';s']).
Proof.
  eapply ArithmeticSubstitutionTransport.substitute_transport.
  - exact (replacement_original G P H).
  - exact (lookup_original G P H).
  - exact (shift_original G P H).
  - exact (target_original G P H).
  - exact (lookup_capacity G P H).
  - exact (shift_capacity G P H).
  - exact (substitution_capacity G P H).
  - apply zero.
  - exact HK.
  - exact HB.
  - exact (ArithmeticModelCarrier.original_fact G _ _ _ _ Scope [n;U]
      (replacement_lookup_bound G P H) (replacement_original G P H) (lookup_original G P H) HU).
  - exact HU'.
  - exact (old_replacement_fact G P Substitute _ H HO).
  - exact HS'.
  - exact HB'.
Defined.
End ArithmeticTypingShiftOperations.
Print Assumptions ArithmeticTypingShiftOperations.classifier_shift.
Print Assumptions ArithmeticTypingShiftOperations.product_shift.
Print Assumptions ArithmeticTypingShiftOperations.application_substitution.
