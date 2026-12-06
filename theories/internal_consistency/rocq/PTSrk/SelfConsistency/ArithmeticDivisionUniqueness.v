(** Supplied quotient/remainder certificates are unique inside EA. No division
    function or totality axiom is added: these are deductions from the equations
    and strict remainder bounds already present in the table syntax. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
  ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticMultiplicationOrder ArithmeticDiscreteOrder.
Module ArithmeticDivisionUniqueness.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDiscreteOrder.ArithmeticDiscreteOrder.
Definition strict_conflict G T a q r q' r'
  (HT:derives G (Eq T (Add (Mul a q) r)))
  (HR:derives G (Le (Succ r) a))
  (HU:derives G (Eq T (Add (Mul a q') r')))
  (HQ:derives G (Le (Succ q) q')) : derives G Bot.
Proof.
  assert (Hstep:derives G (Le (Succ (Add (Mul a q) r)) (Mul a (Succ q)))).
  { eapply left_equality;[apply arithmetic,addition_successor|].
    eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
    apply ArithmeticAdditionOrder.right_monotone;exact HR. }
  pose proof (ArithmeticMultiplicationOrder.right_monotone G a (Succ q) q' HQ) as HM.
  pose proof (ArithmeticOrderDeductions.transitive _ _ _ _ Hstep HM) as HL.
  pose proof (ArithmeticOrderDeductions.transitive _ _ _ _ HL (extend_right G (Mul a q') r')) as Hsum.
  apply (imp_elim _ _ _ (successor_impossible G T)).
  eapply left_equality;[apply successor,symmetry;exact HT|].
  eapply right_equality;[apply symmetry;exact HU|exact Hsum].
Defined.
Definition quotient G T a q r q' r'
  (HT:derives G (Eq T (Add (Mul a q) r)))
  (HR:derives G (Le (Succ r) a))
  (HU:derives G (Eq T (Add (Mul a q') r')))
  (HS:derives G (Le (Succ r') a)) : derives G (Eq q q').
Proof.
  eapply or_elim;[apply compare| |].
  - eapply or_elim;[apply discrete,here|apply here|].
    apply false_elim;eapply strict_conflict with (T:=T) (a:=a) (q:=q) (r:=r) (q':=q') (r':=r').
    + apply under,under;exact HT.
    + apply under,under;exact HR.
    + apply under,under;exact HU.
    + apply here.
  - apply false_elim;eapply strict_conflict with (T:=T) (a:=a) (q:=q') (r:=r') (q':=q) (r':=r).
    + apply under;exact HU.
    + apply under;exact HS.
    + apply under;exact HT.
    + apply here.
Defined.
Definition remainder G T a q r q' r'
  (HT:derives G (Eq T (Add (Mul a q) r)))
  (HR:derives G (Le (Succ r) a))
  (HU:derives G (Eq T (Add (Mul a q') r')))
  (HS:derives G (Le (Succ r') a)) : derives G (Eq r r').
Proof.
  pose proof (quotient G T a q r q' r' HT HR HU HS) as HQ.
  apply (cancel_left G r r' (Mul a q)).
  eapply ArithmeticEquality.transitivity;[apply symmetry;exact HT|].
  eapply ArithmeticEquality.transitivity;[exact HU|].
  apply symmetry,addition_left,multiplication_right;exact HQ.
Defined.
End ArithmeticDivisionUniqueness.
Print Assumptions ArithmeticDivisionUniqueness.quotient.
Print Assumptions ArithmeticDivisionUniqueness.remainder.
