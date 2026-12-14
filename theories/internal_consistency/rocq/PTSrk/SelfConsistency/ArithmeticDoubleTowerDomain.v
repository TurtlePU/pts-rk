(** The literal doubled tower domain: p belongs exactly when its quotient by
    two belongs to the tower domain. Its downward closure is an EA deduction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticFormulaScopes ArithmeticDomainSyntax ArithmeticScopedRenaming ArithmeticLogicalDeductions
  ArithmeticTowerSyntax ArithmeticTowerDeductions ArithmeticHalvingDeductions ArithmeticHalvingOrder.
Module ArithmeticDoubleTowerDomain.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticFormulaScopes.ArithmeticFormulaScopes
  ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticScopedRenaming.ArithmeticScopedRenaming
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerDeductions.ArithmeticTowerDeductions
  ArithmeticHalvingDeductions.ArithmeticHalvingDeductions ArithmeticHalvingOrder.ArithmeticHalvingOrder.
Definition domain:=Ex (And (half (Var 1) (Var 0)) (domain_at tower_domain 0)).
Theorem domain_scope : formula_scope 1 domain.
Proof. vm_compute;repeat split;repeat constructor. Qed.
Definition downward G i j : derives G (Imp (domain_at domain i)
  (Imp (Le (Var j) (Var i)) (domain_at domain j))).
Proof.
  apply imp_intro,imp_intro.
  match goal with |-derives (?A::?G) _=>pose proof (here G A) as HL end.
  eapply ex_elim;[apply under,here|];carry_shift HL HL1.
  match goal with |-derives (?A::?G) _=>pose proof (here G A) as HP end.
  eapply ex_elim;[apply (ArithmeticHalvingDeductions.total _ (S j))|].
  carry_shift HL1 HL2;carry_shift HP HQ.
  apply (ex_intro _ _ (Var 0)).
  conclusion (And (half (Var (S (S j))) (Var 0)) (domain_at tower_domain 0)).
  apply and_intro;[eapply and_right;apply here|].
  eapply imp_elim;[eapply imp_elim;[apply (ArithmeticTowerDeductions.downward _ 1 0)|eapply and_right;exact HQ]|].
  eapply ArithmeticHalvingOrder.monotone.
  - eapply and_right;apply here.
  - eapply and_left;exact HQ.
  - exact HL2.
Defined.
Theorem standard_domain v : holds v domain<->
  holds (extend (v 0/2) v) tower_domain.
Proof.
  unfold domain;rewrite (unary_zero tower_domain ArithmeticTowerSyntax.domain_scope);cbn [holds].
  split.
  - intros [h [HH HS]];apply half_meaning in HH;cbn [term_value extend] in HH;subst h;exact HS.
  - intro H;exists (v 0/2);split;[apply half_meaning;reflexivity|exact H].
Qed.
End ArithmeticDoubleTowerDomain.
Print Assumptions ArithmeticDoubleTowerDomain.downward.
Print Assumptions ArithmeticDoubleTowerDomain.standard_domain.
