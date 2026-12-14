(** Internal prefix closure of the literal tower certificates. The terminal
    value is recovered from the last bounded row; no total superexponential
    function, standard-model soundness or extra arithmetic axiom is used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticBoundedDigits ArithmeticTableDigits ArithmeticTowerSyntax ArithmeticDomainSyntax
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticPrefixDeductions.
Module ArithmeticTowerDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticTowerSyntax.ArithmeticTowerSyntax
  ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticPrefixDeductions.ArithmeticPrefixDeductions.

Definition segment_downward G h k M b T (H:derives G (Le k h))
  (P:derives G (segment h M b T)) : derives G (segment k M b T).
Proof.
  apply and_intro.
  - eapply transitive;[exact H|eapply and_left;exact P].
  - apply and_intro;[eapply and_left;eapply and_right;exact P|].
    apply and_intro;[eapply and_left;eapply and_right;eapply and_right;exact P|].
    eapply restrict;[exact H|eapply and_right;eapply and_right;eapply and_right;exact P].
Defined.
Ltac carry_shift H name := match goal with |-derives (?A::?G) _=>
  pose proof (under _ A _ (renaming _ _ S H)) as name end.
Ltac conclusion A := match goal with |-derives ?G _=>change (derives G A) end.

Definition available_downward G i j (H:derives G (Le (Var j) (Var i)))
  (P:derives G (available (Var i))) : derives G (available (Var j)).
Proof.
  eapply ex_elim;[exact P|];carry_shift H H1.
  eapply ex_elim;[apply here|];carry_shift H1 H2.
  eapply ex_elim;[apply here|];carry_shift H2 H3.
  apply (ex_intro _ _ (Var 2)),(ex_intro _ _ (Var 1)),(ex_intro _ _ (Var 0)).
  conclusion (segment (Var (S (S (S j)))) (Var 2) (Var 1) (Var 0)).
  eapply segment_downward;[exact H3|apply here].
Defined.
Definition tower_exists i:=Ex (tower (Var (S i)) (Var 0)).
Definition exists_available G i (P:derives G (tower_exists i)) : derives G (available (Var i)).
Proof.
  eapply ex_elim;[exact P|].
  eapply ex_elim;[apply here|].
  eapply ex_elim;[apply here|].
  eapply ex_elim;[apply here|].
  apply (ex_intro _ _ (Var 2)),(ex_intro _ _ (Var 1)),(ex_intro _ _ (Var 0)).
  conclusion (segment (Var (S (S (S (S i))))) (Var 2) (Var 1) (Var 0)).
  eapply and_left;apply here.
Defined.
Definition available_exists G i (P:derives G (available (Var i))) : derives G (tower_exists i).
Proof.
  eapply ex_elim;[exact P|].
  eapply ex_elim;[apply here|].
  eapply ex_elim;[apply here|].
  match goal with |-derives (?A::?G) _=>pose proof (here G A) as HP end.
  match goal with |-derives ?G _=>
    assert (HN:derives G (node (Var 0) (Var 1) (Var 2) (Var (S (S (S i)))))) end.
  { pose proof (all_elim _ _ (Var (S (S (S i))))
      (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP)))) as Q.
    eapply imp_elim;[exact Q|apply reflexive]. }
  eapply ex_elim;[exact HN|];carry_shift HP HQ.
  apply (ex_intro _ _ (Var 0)),(ex_intro _ _ (Var 3)),
    (ex_intro _ _ (Var 2)),(ex_intro _ _ (Var 1)).
  conclusion (And
    (segment (Var (S (S (S (S i))))) (Var 3) (Var 2) (Var 1))
    (digitF (Var 1) (Var 2) (Var (S (S (S (S i))))) (Var 0))).
  apply and_intro;[exact HQ|eapply and_left;eapply and_right;apply here].
Defined.
Definition downward G i j : derives G
  (Imp (domain_at tower_domain i)
    (Imp (Le (Var j) (Var i)) (domain_at tower_domain j))).
Proof.
  apply imp_intro,imp_intro.
  conclusion (tower_exists j).
  apply available_exists;eapply available_downward;[apply here|].
  apply exists_available;apply under,here.
Defined.
End ArithmeticTowerDeductions.
Print Assumptions ArithmeticTowerDeductions.segment_downward.
Print Assumptions ArithmeticTowerDeductions.available_downward.
Print Assumptions ArithmeticTowerDeductions.exists_available.
Print Assumptions ArithmeticTowerDeductions.available_exists.
Print Assumptions ArithmeticTowerDeductions.downward.
