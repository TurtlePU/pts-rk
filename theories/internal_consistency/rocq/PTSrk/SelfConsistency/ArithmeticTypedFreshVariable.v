(** The fresh variable is typed using the actual extended context and
    the computed Shift of its declaration; every new guard is derived. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticContextInsertionScoping ArithmeticInsertionScopeSteps ArithmeticInsertionConstructors ArithmeticModelCarrier ArithmeticStructuralCallBounds ArithmeticAuxiliaryTypingConstructors ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier ArithmeticTypingShiftHeads ArithmeticTypingNormalCarrier ArithmeticNumericConstructors ArithmeticContextSuccessorView ArithmeticContextSerialization ArithmeticLookupShiftSetup ArithmeticLookupConstructors ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticTypedInsertion ArithmeticSerializationBounds ArithmeticSuccessorDeductions.
Module ArithmeticTypedFreshVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup ArithmeticTypingShiftModels.ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier.ArithmeticTypingShiftCarrier.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Definition serialization_cover G P (HM:derives G (conditions P)) : derives G
 (Le (ArithmeticSerializationBounds.limit (context_bound P)) (out_bound P)).
Proof. eapply transitive;[apply extend_right|exact (lookup_target_capacity G P HM)]. Defined.
Definition lookup_cover G P (HM:derives G (conditions P)) : derives G
 (Le (invoke Lookup [context_bound P;context_bound P;context_bound P]) (out_bound P)).
Proof. eapply transitive;[|exact (lookup_target_capacity G P HM)].
 unfold ArithmeticLookupShiftSetup.target_limit;eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition zero_numeral G P (HM:derives G (conditions P)) : derives G
 (fact (out_original P) (Succ (out_bound P)) Natural [nc 0;Zero]).
Proof.
 eapply ArithmeticModelCarrier.original_fact;
 [eapply transitive;[exact (replacement_shift_bound G P HM)|exact (shift_target_bound G P HM)]|
  exact (replacement_original G P HM)|exact (target_original G P HM)|].
 eapply ArithmeticNumericConstructors.zero;[exact (replacement_original G P HM)|].
 exact (ArithmeticTypingNormalCarrier.natural_zero_bound G _ _ (declaration_capacity G P HM)).
Defined.
Definition lookup G P n D A u (HM:derives G (conditions P))
 (HD:derives G (fact (context_table P) (Succ (context_bound P)) Context [Succ n;binary GExtend D A]))
 (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Zero;A;u])) : derives G
 (fact (out_original P) (Succ (out_bound P)) Lookup [binary GExtend D A;Zero;u]).
Proof.
 eapply ArithmeticLookupConstructors.zero;[exact (target_original G P HM)| |exact (shifted_fact G P Shift _ HM HS)|].
 - eapply ArithmeticContextSerialization.context_code;
   [exact (context_original G P HM)|exact (target_original G P HM)|exact (serialization_cover G P HM)|].
   exact (and_left _ _ _ (ArithmeticContextSuccessorView.children G _ _ n D A (context_original G P HM) HD)).
 - eapply transitive;[|exact (lookup_cover G P HM)].
   apply pair_monotone;[apply reflexive|apply pair_monotone;
    [apply reflects;exact (field_bound G _ _ Context [Succ n;binary GExtend D A] 1 HD)|
    apply pair_monotone;[apply zero|apply pair_monotone;[exact (ArithmeticTypingShiftHeads.shift_field G P Shift [Zero;A;u] 2 HM HS)|apply reflexive]]]].
Defined.
Definition construct G P n D A u (HM:derives G (conditions P))
 (HE:derives G (ArithmeticTypedInsertion.extension P n D A))
 (HS:derives G (fact (shift_table P) (Succ (shift_bound P)) Shift [Zero;A;u]))
 (BV:derives G (Le (unary TVar (nc 0)) (context_bound P))) : derives G
 (fact (out_aux P) (Succ (out_aux_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
  [Succ n;binary GExtend D A;unary TVar (nc 0);u]).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ HE)) as HD.
 eapply ArithmeticAuxiliaryTypingConstructors.variable;
 [exact (target_auxiliary G P HM)|exact (external_capacity G P HM)|eapply and_right;eapply and_right;exact HE|
  exact (zero_numeral G P HM)|exact (lookup G P n D A u HM HD HS)|apply ArithmeticSuccessorDeductions.successor_monotone,zero|].
 eapply transitive;[|exact (typing_capacity G P HM)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;
 [apply reflects;exact (field_bound G _ _ Context [Succ n;binary GExtend D A] 0 HD)|apply pair_monotone;
 [apply reflects;exact (field_bound G _ _ Context [Succ n;binary GExtend D A] 1 HD)|apply pair_monotone;
 [exact BV|apply pair_monotone;[exact (ArithmeticTypingShiftHeads.shift_field G P Shift [Zero;A;u] 2 HM HS)|apply reflexive]]]]].
Defined.
End ArithmeticTypedFreshVariable.
Print Assumptions ArithmeticTypedFreshVariable.construct.
