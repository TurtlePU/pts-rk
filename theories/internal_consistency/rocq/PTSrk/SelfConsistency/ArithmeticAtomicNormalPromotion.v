(** The Normal call is smaller than the same AtomicNormal call, so the
    literal wrapper is available in the same finite normalized carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticTreeDeductions ArithmeticStructuralCallBounds
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalConstructors.
Module ArithmeticAtomicNormalPromotion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticTreeDeductions.ArithmeticTreeDeductions
  ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition head_bound G n t : derives G (Le (invoke Lookup [n;t]) (invoke Maximum [n;t])).
Proof. unfold invoke;apply pair_monotone;[apply numeral_order;cbn;lia|apply reflexive]. Defined.
Definition atomic_normal G V R d N n t
  (HM:derives G (ArithmeticNormalizedFacts.model V R d N (Succ V)))
  (HF:derives G (fact N (Succ V) Maximum [n;t])) : derives G (fact N (Succ V) Lookup [n;t]).
Proof. eapply ArithmeticNormalConstructors.atomic;[exact HM|exact HF|].
  eapply transitive;[apply head_bound|apply reflects;eapply and_left;exact HF]. Defined.
End ArithmeticAtomicNormalPromotion.
Print Assumptions ArithmeticAtomicNormalPromotion.atomic_normal.
