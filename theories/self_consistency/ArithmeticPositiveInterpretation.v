(** Positive operators can act on any bounded arithmetic predicate. Their
    interpretation agrees internally with every literal finite truth table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticEarlierValidity ArithmeticClauseRenaming ArithmeticFiniteComprehension ArithmeticFiniteSets
  ArithmeticFiniteSetActions ArithmeticPositiveSyntax.
Module ArithmeticPositiveInterpretation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticEarlierValidity.ArithmeticEarlierValidity
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax.
Fixpoint interpret p I n := match p with
| Guard A=>A
| Reference t=>And (Le (Succ t) n) (inst t I)
| Both p q=>And (interpret p I n) (interpret q I n)
| Either p q=>Or (interpret p I n) (interpret q I n)
| Every b p=>BAll b (interpret p (insert I) (shift_term n))
| SomeValue b p=>BEx b (interpret p (insert I) (shift_term n)) end.
Lemma interpret_rename p : forall I n f,rename_formula f (interpret p I n)=
  interpret (rename f p) (rename_formula (lift_rename f) I) (rename_term f n).
Proof.
  induction p;intros;cbn [interpret rename rename_formula rename_term];
    rewrite ?renamed_instance,?IHp1,?IHp2;try reflexivity.
  all:cbn [BAll BEx rename_formula rename_term];rewrite IHp,insert_rename,!rename_shift;reflexivity.
Qed.
Lemma interpret_bounded p (HP:bounded_expression p) : forall I n,bounded I->bounded (interpret p I n).
Proof.
  induction HP;intros;cbn [interpret].
  - exact H.
  - apply bounded_and;[constructor|apply substitution_bounded;assumption].
  - apply bounded_and;auto.
  - apply bounded_or;auto.
  - apply bounded_all,IHHP,rename_bounded;assumption.
  - apply bounded_ex,IHHP,rename_bounded;assumption.
Qed.
Definition decode p : forall G I T n,derives G (realizes I T n)->derives G (formula_of p T n)->
  derives G (interpret p I n).
Proof.
  induction p;intros G I T n HR H;cbn [formula_of interpret] in *.
  - exact H.
  - apply and_intro;[eapply and_left;exact H|].
    eapply forward;[eapply use_member;[exact HR|eapply and_left;exact H]|eapply and_right;exact H].
  - apply and_intro;[eapply IHp1|eapply IHp2];try exact HR;[eapply and_left|eapply and_right];exact H.
  - eapply or_elim;[exact H|apply or_left;eapply IHp1|apply or_right;eapply IHp2];
      [apply under;exact HR|apply here|apply under;exact HR|apply here].
  - pose proof (fresh_all G _ H) as D.
    pose proof (renaming _ _ S HR) as K;rewrite realizes_rename in K.
    apply all_intro,imp_intro;eapply IHp;[apply under;exact K|].
    eapply imp_elim;[apply under;exact D|apply here].
  - pose proof (renaming _ _ S HR) as K;rewrite realizes_rename in K.
    eapply ex_elim;[exact H|];apply fresh_exists,and_intro;[eapply and_left;apply here|].
    eapply IHp;[apply under;exact K|eapply and_right;apply here].
Defined.
Definition encode p : forall G I T n,derives G (realizes I T n)->derives G (interpret p I n)->
  derives G (formula_of p T n).
Proof.
  induction p;intros G I T n HR H;cbn [formula_of interpret] in *.
  - exact H.
  - apply and_intro;[eapply and_left;exact H|].
    eapply backward;[eapply use_member;[exact HR|eapply and_left;exact H]|eapply and_right;exact H].
  - apply and_intro;[eapply IHp1|eapply IHp2];try exact HR;[eapply and_left|eapply and_right];exact H.
  - eapply or_elim;[exact H|apply or_left;eapply IHp1|apply or_right;eapply IHp2];
      [apply under;exact HR|apply here|apply under;exact HR|apply here].
  - pose proof (fresh_all G _ H) as D.
    pose proof (renaming _ _ S HR) as K;rewrite realizes_rename in K.
    apply all_intro,imp_intro;eapply IHp;[apply under;exact K|].
    eapply imp_elim;[apply under;exact D|apply here].
  - pose proof (renaming _ _ S HR) as K;rewrite realizes_rename in K.
    eapply ex_elim;[exact H|];apply fresh_exists,and_intro;[eapply and_left;apply here|].
    eapply IHp;[apply under;exact K|eapply and_right;apply here].
Defined.
End ArithmeticPositiveInterpretation.
Print Assumptions ArithmeticPositiveInterpretation.decode.
Print Assumptions ArithmeticPositiveInterpretation.encode.
