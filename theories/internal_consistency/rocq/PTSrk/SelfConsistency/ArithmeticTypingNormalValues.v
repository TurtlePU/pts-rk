(** Construct normal sort and product types using the literal auxiliary
    normal-form constructors. Domain readback and codomain normality are
    transported by proved internal model inclusion. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallCongruence ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeCarrier ArithmeticNormalConstructors ArithmeticNormalizedProgram
  ArithmeticNormalizedFacts ArithmeticNormalCallBounds ArithmeticNormalLookupCarrier ArithmeticTypingNormalCarrier ArithmeticReadbackNormalTransport.
Module ArithmeticTypingNormalValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallCongruence.ArithmeticCallCongruence
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeCarrier.ArithmeticScopeCarrier
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalCallBounds.ArithmeticNormalCallBounds ArithmeticNormalLookupCarrier.ArithmeticNormalLookupCarrier
  ArithmeticTypingNormalCarrier.ArithmeticTypingNormalCarrier.
Definition scope_equal G n a k t W (HN:derives G (Eq n k)) (HA:derives G (Eq a t))
  (HB:derives G (Le (invoke Scope [k;t]) W)) : derives G (Le (invoke Scope [n;a]) W).
Proof. eapply left_equality;[apply symmetry;apply call_two_equal;[exact HN|exact HA]|exact HB]. Defined.
Definition normal_equal G n a k t Z (HN:derives G (Eq n k)) (HA:derives G (Eq a t))
  (HB:derives G (Le (both_head k t) Z)) : derives G (Le (both_head n a) Z).
Proof. eapply left_equality;[apply symmetry;apply addition;apply call_two_equal;[exact HN|exact HA|exact HN|exact HA]|exact HB]. Defined.
Definition sort_normal G W Z S U n a v (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HU:derives G (model Z S (Succ W) U (Succ Z)))
  (HF:derives G (ArithmeticCheckerFacts.fact S (Succ W) Natural [a;v]))
  (HB:derives G (Le (invoke Scope [n;unary TSort a]) W))
  (HN:derives G (Le (both_head n (unary TSort a)) Z)) : derives G (fact U (Succ Z) Normal [n;unary TSort a]).
Proof.
  eapply ArithmeticNormalConstructors.atomic;[exact HU| |eapply transitive;[exact (kind_bound G true n (unary TSort a))|exact HN]].
  eapply (ArithmeticNormalConstructors.leaf _ false);[exact HU| |eapply transitive;[exact (kind_bound G false n (unary TSort a))|exact HN]].
  eapply (ArithmeticScopeConstructors.leaf _ false);[exact HS|exact HF|apply eq_reflexivity|exact HB].
Defined.
Definition product_normal G V B W Z R S T U n a d A Btype
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model Z S (Succ W) U (Succ Z)))
  (HA:derives G (fact T (Succ V) ReadN [n;a;d;A])) (HB:derives G (fact T (Succ V) Normal [Succ n;Btype]))
  (HN:derives G (Le (both_head n (binary TPi A Btype)) Z)) :
  derives G (fact U (Succ Z) Normal [n;binary TPi A Btype]).
Proof.
  eapply ArithmeticNormalConstructors.atomic;[exact HU| |eapply transitive;[exact (kind_bound G true n (binary TPi A Btype))|exact HN]].
  eapply (ArithmeticNormalConstructors.node _ PiNode);[exact HU| | |eapply transitive;[exact (kind_bound G false n (binary TPi A Btype))|exact HN]].
  - eapply (ArithmeticReadbackNormalTransport.readback_normal _ true);
      [eapply original_bound;exact HC|eapply readback_capacity;exact HZ|exact HR|exact HS|exact HT|exact HU|exact HA].
  - eapply lift_aux;[exact HC|exact HZ|exact HR|exact HS|exact HT|exact HU|exact HB].
Defined.
End ArithmeticTypingNormalValues.
Print Assumptions ArithmeticTypingNormalValues.sort_normal.
Print Assumptions ArithmeticTypingNormalValues.product_normal.
