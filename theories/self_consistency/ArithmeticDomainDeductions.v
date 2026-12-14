(** Actual EA deductions for bounded quantifiers over a downward-closed
    unary domain. Downward closure is explicit deduction data, not truth in
    the standard model or an additional axiom of the arithmetic calculus. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticFormulaSubstitution ArithmeticDomainSyntax ArithmeticLogicalDeductions.
Module ArithmeticDomainDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Definition fresh_all G A (d:derives G (All A)) : derives (map shift_formula G) A.
Proof. pose proof (all_elim _ _ (Var 0) (renaming G (All A) S d)) as H.
  change (derives (map shift_formula G) (inst (Var 0) (rename_formula (lift_rename S) A))) in H.
  rewrite instantiate_lift_shift in H;exact H. Defined.
Definition fresh_exists G A (d:derives G A) : derives G (shift_formula (Ex A)).
Proof. apply (ex_intro _ _ (Var 0));rewrite instantiate_lift_shift;exact d. Defined.
Ltac relax d := refine (weaken _ _ _ _ d);intros X HX;cbn [map In] in *;tauto.
Ltac local_fact := apply assumption;cbn [In];auto.

Section Domain.
Variable D:formula.
Definition admitted n G:=forall i,i<n->derives G (domain_at D i).
Definition shift_admitted n G (H:admitted n G) i (HI:i<n) :
  derives (map shift_formula G) (domain_at D (S i)).
Proof. pose proof (renaming _ _ S (H i HI)) as R;rewrite at_rename in R;exact R. Defined.
Definition extend_admitted n G H (HG:admitted n G)
  (HI:incl (map shift_formula G) H) (HZ:derives H (domain_at D 0)) : admitted (S n) H.
Proof. intros [|i] Ei;[exact HZ|];eapply weaken;[exact HI|exact (shift_admitted n G HG i ltac:(lia))]. Defined.

Variable downward:forall G i j,
  derives G (Imp (domain_at D i) (Imp (Le (Var j) (Var i)) (domain_at D j))).
Definition below G i j (d:derives G (domain_at D i)) (e:derives G (Le (Var j) (Var i))) :
  derives G (domain_at D j):=imp_elim _ _ _ (imp_elim _ _ _ (downward G i j) d) e.

Definition all_equivalence n b A B G (Hb:b<n) (HG:admitted n G)
  (HE:forall H,admitted (S n) H->derives H (Iff A B)) :
  derives G (Iff (BAll (Var b) A)
    (All (Imp (domain_at D 0) (Imp (Le (Var 0) (Var (S b))) B)))).
Proof.
  apply and_intro.
  - apply imp_intro,all_intro,imp_intro,imp_intro.
    match goal with |-derives ?H _=>
      assert (HZ:derives H (domain_at D 0)) by local_fact;
      assert (HA:admitted (S n) H) by
        (apply (extend_admitted n G H HG);[intros X HX;cbn [map In];tauto|exact HZ]) end.
    pose proof (fresh_all _ _ (here G (BAll (Var b) A))) as P.
    cbn [BAll shift_term rename_term] in P.
    eapply forward;[apply HE,HA|eapply imp_elim;[relax P|local_fact]].
  - apply imp_intro,all_intro,imp_intro.
    match goal with |-derives ?H _=>
      assert (HZ:derives H (domain_at D 0)) by
        (eapply below;[relax (shift_admitted n G HG b Hb)|local_fact]);
      assert (HA:admitted (S n) H) by
        (apply (extend_admitted n G H HG);[intros X HX;cbn [map In];tauto|exact HZ]) end.
    pose proof (fresh_all _ _ (here G (All (Imp (domain_at D 0) (Imp (Le (Var 0) (Var (S b))) B))))) as P.
    eapply backward;[apply HE,HA|eapply imp_elim;[eapply imp_elim;[relax P|exact HZ]|local_fact]].
Defined.

Definition ex_equivalence n b A B G (Hb:b<n) (HG:admitted n G)
  (HE:forall H,admitted (S n) H->derives H (Iff A B)) :
  derives G (Iff (BEx (Var b) A)
    (Ex (And (domain_at D 0) (And (Le (Var 0) (Var (S b))) B)))).
Proof.
  apply and_intro;apply imp_intro;eapply ex_elim;[apply here| |apply here|].
  - match goal with |-derives ?H _=>
      assert (HL:derives H (Le (Var 0) (Var (S b)))) by (eapply and_left;local_fact);
      assert (HZ:derives H (domain_at D 0)) by
        (eapply below;[relax (shift_admitted n G HG b Hb)|exact HL]);
      assert (HA:admitted (S n) H) by
        (apply (extend_admitted n G H HG);[intros X HX;cbn [map In];tauto|exact HZ]) end.
    apply fresh_exists;apply and_intro;[exact HZ|apply and_intro;[exact HL|]].
    eapply forward;[apply HE,HA|eapply and_right;apply here].
  - match goal with |-derives ?H _=>
      assert (HZ:derives H (domain_at D 0)) by (eapply and_left;apply here);
      assert (HA:admitted (S n) H) by
        (apply (extend_admitted n G H HG);[intros X HX;cbn [map In];tauto|exact HZ]) end.
    apply fresh_exists;apply and_intro.
    + eapply and_left;eapply and_right;apply here.
    + eapply backward;[apply HE,HA|eapply and_right;eapply and_right;apply here].
Defined.
End Domain.
End ArithmeticDomainDeductions.
Print Assumptions ArithmeticDomainDeductions.all_equivalence.
Print Assumptions ArithmeticDomainDeductions.ex_equivalence.
