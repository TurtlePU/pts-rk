(** Type an old-context identity variable in the constructed target typing
    model, retaining the actual numeral, lookup and well-formedness premises. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticStructuralCallBounds
 ArithmeticTypingShiftSetup ArithmeticTypingShiftModels ArithmeticTypingShiftCarrier ArithmeticAuxiliaryTypingConstructors.
Module ArithmeticTypedSingleVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Definition source_context_cover G P (MP:derives G (conditions P)) :
 derives G (Le (src_bound P) (context_bound P)).
Proof. eapply transitive;[exact (ArithmeticTypingShiftCarrier.source_replacement_bound G P MP)|
 exact (ArithmeticTypingShiftCarrier.replacement_context_bound G P MP)]. Defined.
Definition construct G P n D i a A
 (MP:derives G (conditions P))
 (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]))
 (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;i]))
 (HL:derives G (fact (src_original P) (Succ (src_bound P)) Lookup [D;i;A]))
 (HI:derives G (Le (Succ i) n))
 (BV:derives G (Le (unary TVar a) (context_bound P))) :
 derives G (fact (out_aux P) (Succ (out_aux_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;unary TVar a;A]).
Proof.
 eapply ArithmeticAuxiliaryTypingConstructors.variable;
 [exact (target_auxiliary G P MP)|exact (ArithmeticTypingShiftModels.external_capacity G P MP)|
  exact (ArithmeticTypingShiftCarrier.auxiliary_fact G P ArithmeticNormalizedProgram.Wf [n;D] MP HD)|
  exact (ArithmeticTypingShiftCarrier.old_fact G P Natural [a;i] MP HN)|
  exact (ArithmeticTypingShiftCarrier.old_fact G P Lookup [D;i;A] MP HL)|exact HI|].
 eapply transitive;[|exact (ArithmeticTypingShiftModels.typing_capacity G P MP)].
 apply pair_monotone;[apply reflexive|apply pair_monotone;
 [eapply transitive;[apply reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D] 0 HD)|exact (source_context_cover G P MP)]|apply pair_monotone;
 [eapply transitive;[apply reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D] 1 HD)|exact (source_context_cover G P MP)]|apply pair_monotone;
 [exact BV|apply pair_monotone;
 [eapply transitive;[apply reflects;exact (field_bound G _ _ Lookup [D;i;A] 2 HL)|exact (source_context_cover G P MP)]|apply reflexive]]]]].
Defined.
End ArithmeticTypedSingleVariable.
Print Assumptions ArithmeticTypedSingleVariable.construct.
