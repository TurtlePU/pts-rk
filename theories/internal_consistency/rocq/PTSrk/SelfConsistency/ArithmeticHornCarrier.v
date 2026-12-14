(** Increasing the bounded local-witness carrier of the original Horn
    operator preserves every instance, without changing its clauses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticPositiveSyntax ArithmeticBoundedHornOperator.
Module ArithmeticHornCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator.
Definition witness_monotone k : forall G V W e T n,derives G (Le V W)->
  derives G (formula_of (witnesses k V e) T n)->derives G (formula_of (witnesses k W e) T n).
Proof.
  induction k;intros G V W e T n HL HP;cbn [witnesses formula_of] in *;[exact HP|].
  pose proof (renaming _ _ S HL) as K.
  eapply ex_elim;[exact HP|];apply fresh_exists,and_intro.
  - eapply transitive;[eapply and_left;apply here|apply under;exact K].
  - eapply IHk;[apply under;exact K|eapply and_right;apply here].
Defined.
Definition clause_monotone G c V W T n (HL:derives G (Le V W))
  (HP:derives G (formula_of (clause_operator V c) T n)) : derives G (formula_of (clause_operator W c) T n).
Proof. apply witness_monotone with (V:=V);assumption. Defined.
Definition program_monotone P : forall G V W T n,derives G (Le V W)->
  derives G (formula_of (operator P V) T n)->derives G (formula_of (operator P W) T n).
Proof.
  induction P;intros G V W T n HL HP;cbn [operator formula_of] in *;[exact HP|].
  eapply or_elim;[exact HP|apply or_left;eapply clause_monotone|apply or_right;eapply IHP];
    [apply under;exact HL|apply here|apply under;exact HL|apply here].
Defined.
End ArithmeticHornCarrier.
Print Assumptions ArithmeticHornCarrier.witness_monotone.
Print Assumptions ArithmeticHornCarrier.program_monotone.
