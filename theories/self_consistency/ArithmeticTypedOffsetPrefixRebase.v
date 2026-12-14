(** Start a prefix from actual root scope and output-table well-formedness.
    Rebasing a retained context does not assert its well-formedness in the
    older source table. The literal prefix state is unchanged. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticFactTransport ArithmeticContextSerialization ArithmeticOffsetPrefixLookup ArithmeticTypedOffsetPrefix
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetInsertion.
Module ArithmeticTypedOffsetPrefixRebase.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticTypingOffsetInsertion.ArithmeticTypingOffsetInsertion.
Definition initial G P n D (H:derives G (conditions P))
 (SD:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [n;D]))
 (HW:derives G (fact (out_aux P) (Succ (out_aux_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D])):
 derives G (ArithmeticTypedOffsetPrefix.state P n D Zero D).
Proof.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact (scope_fact G P Context _ H SD)].
   split;[apply symmetry;apply arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]].
 - apply and_intro.
   + exact (ArithmeticContextSerialization.context_code G _ _ _ _ n D (scope_original G P H)
     (target_original G P H) (serialization_capacity G P H) SD).
   + apply and_intro.
     * eapply ArithmeticFactTransport.transport;[|exact HW].
       split;[apply symmetry;apply arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]].
     * exact (ArithmeticOffsetPrefixLookup.identity G _ _ _ _ _ D (lookup_ready G P H) (scope_target G P H)).
Defined.
Definition rebase G P n D d E (H:derives G (conditions P))
 (SC:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [Add n d;E]))
 (SP:derives G (ArithmeticTypedOffsetPrefix.state P n D d E)):
 derives G (ArithmeticTypedOffsetPrefix.state P (Add n d) E Zero E).
Proof. eapply initial;[exact H|exact SC|eapply and_left;eapply and_right;eapply and_right;exact SP]. Defined.
End ArithmeticTypedOffsetPrefixRebase.
Print Assumptions ArithmeticTypedOffsetPrefixRebase.initial.
Print Assumptions ArithmeticTypedOffsetPrefixRebase.rebase.
