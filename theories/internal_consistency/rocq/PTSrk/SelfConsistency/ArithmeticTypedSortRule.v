(** The literal sort typing clause needs bounds on its actual arguments,
    not inclusion of the whole original-model carrier in the typing carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticHornInstanceSyntax
 ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedConstruction
 ArithmeticAuxiliaryTypingConstructors ArithmeticNumericFiniteModel.
Module ArithmeticTypedSortRule.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions.ArithmeticPairDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
 ArithmeticNormalizedConstruction.ArithmeticNormalizedConstruction.
Definition numeral_value G V R a v
 (MR:derives G (ArithmeticCheckerFacts.model V R (Succ V)))
 (HN:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [a;v])) : derives G (Le v a).
Proof. exact (ArithmeticNumericFiniteModel.natural_value_bound G R V a v MR
 (and_left _ _ _ HN) (and_right _ _ _ HN)). Defined.
Definition sort G V W R T n D a v
 (MR:derives G (ArithmeticCheckerFacts.model V R (Succ V)))
 (MN:derives G (model W R (Succ V) T (Succ W)))
 (HD:derives G (fact T (Succ W) Wf [n;D]))
 (HN:derives G (ArithmeticCheckerFacts.fact R (Succ V) Natural [a;v]))
 (HB:derives G (Le (query Typing [n;D;unary TSort a;unary TSort (nc 0)]) W)) :
 derives G (fact T (Succ W) Typing [n;D;unary TSort a;unary TSort (nc 0)]).
Proof.
 assert (BA:derives G (Le a W)).
 { eapply transitive;[apply forget_successor,right_bound|].
   eapply transitive;[exact (call_field G (slot Typing) [n;D;unary TSort a;unary TSort (nc 0)] 2)|exact HB]. }
 eapply (instance G typing_sort 26 W R (Succ V) T
  (fun z=>match z with 0=>n|1=>D|2=>a|_=>v end));
 [reflexivity|exact MN| |apply eq_reflexivity| | | |exact HB].
 - intros [|[|[|[|z]]]] Hz;try (cbn in Hz;exfalso;lia).
   + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Wf [n;D] 0 HD).
   + exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G W T Wf [n;D] 1 HD).
   + exact BA.
   + eapply transitive;[exact (numeral_value G V R a v MR HN)|exact BA].
 - apply eq_reflexivity.
 - change (derives G (And (inst (query Wf [n;D]) (predicate T (Succ W))) (Eq Zero Zero))).
   rewrite predicate_inst;apply and_intro;[exact HD|apply eq_reflexivity].
 - change (derives G (And (inst (invoke Natural [a;v]) (predicate R (Succ V))) (Eq Zero Zero))).
   rewrite predicate_inst;apply and_intro;[exact HN|apply eq_reflexivity].
Defined.
End ArithmeticTypedSortRule.
Print Assumptions ArithmeticTypedSortRule.sort.

