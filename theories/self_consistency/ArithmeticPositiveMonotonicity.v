(** EA monotonicity follows by recursion on the positive operator syntax. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticFiniteSetActions
  ArithmeticFiniteComprehension ArithmeticPositiveSyntax.
Module ArithmeticPositiveMonotonicity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticPositiveSyntax.ArithmeticPositiveSyntax.
Definition included X Y n := before (Imp (member (shift_term X) (Var 0))
  (member (shift_term Y) (Var 0))) n.
Lemma included_rename X Y n f : rename_formula f (included X Y n)=
  included (rename_term f X) (rename_term f Y) (rename_term f n).
Proof. unfold included;rewrite before_rename;cbn [rename_formula];rewrite !member_rename,!rename_shift;reflexivity. Qed.
Definition use_included G X Y n i (H:derives G (included X Y n))
  (HI:derives G (Le (Succ i) n)) (HM:derives G (member X i)) : derives G (member Y i).
Proof.
  pose proof (ArithmeticPrefixRules.use_row G _ n i H HI) as D.
  cbn [inst subst_formula] in D;rewrite !member_subst in D;cbn [subst_term replace_zero] in D.
  rewrite !instantiate_shift_term in D;exact (imp_elim _ _ _ D HM).
Defined.
Definition monotone p : forall G X Y n,derives G (included X Y n)->
  derives G (formula_of p X n)->derives G (formula_of p Y n).
Proof.
  induction p;intros G X Y n HL HP;cbn [formula_of] in *.
  - exact HP.
  - apply and_intro;[eapply and_left;exact HP|].
    eapply use_included;[exact HL|eapply and_left;exact HP|eapply and_right;exact HP].
  - apply and_intro;[eapply IHp1|eapply IHp2];try exact HL;
      [eapply and_left|eapply and_right];exact HP.
  - eapply or_elim;[exact HP|apply or_left;eapply IHp1|apply or_right;eapply IHp2];
      [apply under;exact HL|apply here|apply under;exact HL|apply here].
  - pose proof (fresh_all G _ HP) as D.
    pose proof (renaming _ _ S HL) as K;rewrite included_rename in K.
    apply all_intro,imp_intro;eapply IHp;[apply under;exact K|].
    eapply imp_elim;[apply under;exact D|apply here].
  - pose proof (renaming _ _ S HL) as K;rewrite included_rename in K.
    eapply ex_elim;[exact HP|].
    apply fresh_exists,and_intro;[eapply and_left;apply here|].
    eapply IHp;[apply under;exact K|eapply and_right;apply here].
Defined.
End ArithmeticPositiveMonotonicity.
Print Assumptions ArithmeticPositiveMonotonicity.monotone.
