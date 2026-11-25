(** Replacing the ordinary offset model by another one whose input covers
    the current readout always requires a strictly larger output. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticPairDeductions ArithmeticCheckerProgram
 ArithmeticNormalizedProgram ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup.
Module ArithmeticFusedCapturedReturnCapacity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Definition growth G P (model:derives G (ArithmeticTypingOffsetSetup.conditions P)):
 derives G (Le (Succ (src_bound P)) (out_aux_bound P)).
Proof.
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact (ArithmeticTypingOffsetModels.source_context_bound _ _ model)|].
 eapply transitive;[|exact (ArithmeticTypingOffsetSetup.wf_head_capacity _ _ model)].
 unfold ArithmeticNormalizedProgram.query,ArithmeticCheckerProgram.invoke.
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;
 exact (ArithmeticCallBounds.field 0 [context_bound P;context_bound P] G)|apply ArithmeticPairDeductions.right_bound].
Defined.
Definition no_same_readout G h P (model:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (input:derives G (Le h (src_bound P))) (output:derives G (Le (out_aux_bound P) h)):derives G Bot.
Proof.
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact input|].
 eapply transitive;[exact (growth _ _ model)|exact output].
Defined.
End ArithmeticFusedCapturedReturnCapacity.
Print Assumptions ArithmeticFusedCapturedReturnCapacity.no_same_readout.
