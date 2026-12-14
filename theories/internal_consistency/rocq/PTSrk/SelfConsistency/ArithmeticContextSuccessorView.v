(** Parent Context and declaration Scope at a known successor length. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticContextViewSyntax ArithmeticContextViews.
Module ArithmeticContextSuccessorView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition children G B R n D A (HM:derives G (model B R (Succ B)))
  (HF:derives G (fact R (Succ B) Context [Succ n;binary GExtend D A])) :
  derives G (And (fact R (Succ B) Context [n;D]) (fact R (Succ B) Scope [n;A])).
Proof.
  pose proof (ArithmeticContextViews.context_children G B R (Succ n) D A HM HF) as H.
  eapply ex_elim;[exact H|].
  unfold shift_formula;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term].
  match goal with |-derives ?C _=>assert (HE:derives C (Eq (Var 0) (shift_term n))) by
    (apply symmetry;eapply imp_elim;[apply arithmetic,successor_injective|eapply and_left;eapply and_right;apply here]) end.
  apply and_intro.
  - eapply two_equal;[exact HE|apply eq_reflexivity|eapply and_left;eapply and_right;eapply and_right;apply here].
  - eapply two_equal;[exact HE|apply eq_reflexivity|eapply and_right;eapply and_right;eapply and_right;apply here].
Defined.
End ArithmeticContextSuccessorView.
Print Assumptions ArithmeticContextSuccessorView.children.
