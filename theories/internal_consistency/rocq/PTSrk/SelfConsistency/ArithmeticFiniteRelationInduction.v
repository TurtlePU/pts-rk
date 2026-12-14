(** Bounded property induction for the actual least positive finite relation.
    Each application must construct its concrete one-step preservation law. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaSubstitution ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticEarlierValidity ArithmeticFiniteComprehension ArithmeticFiniteSets
  ArithmeticFiniteSetActions ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveMonotonicity
  ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticPositiveInterpretation.
Module ArithmeticFiniteRelationInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticEarlierValidity.ArithmeticEarlierValidity ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions
  ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation ArithmeticPositiveInterpretation.ArithmeticPositiveInterpretation.
Definition preservation p I n := before (Imp
  (interpret p (ArithmeticInductionSyntax.insert I) (shift_term n)) I) n.
Definition invariant I L n := before (Imp (member (shift_term L) (Var 0)) I) n.
Lemma preservation_rename p I n f : rename_formula f (preservation p I n)=
  preservation (rename (lift_rename f) p) (rename_formula (lift_rename f) I) (rename_term f n).
Proof. unfold preservation;rewrite before_rename;cbn [rename_formula];
  rewrite interpret_rename,ArithmeticEarlierValidity.insert_rename,rename_shift;reflexivity. Qed.
Lemma invariant_rename I L n f : rename_formula f (invariant I L n)=
  invariant (rename_formula (lift_rename f) I) (rename_term f L) (rename_term f n).
Proof. unfold invariant;rewrite before_rename;cbn [rename_formula];rewrite member_rename,rename_shift;reflexivity. Qed.
Definition table_closed G p I T n (HR:derives G (realizes I T n))
  (HP:derives G (preservation p I n)) : derives G (closed p T n).
Proof.
  pose proof (fresh_all G _ HR) as Hreal.
  pose proof (fresh_all G _ HP) as Hpres.
  pose proof (renaming _ _ S HR) as Hshift;rewrite realizes_rename in Hshift.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply backward.
  - eapply imp_elim;[eapply imp_elim;[relax Hreal|apply under,under,here]|apply under,here].
  - eapply imp_elim.
    + eapply imp_elim;[eapply imp_elim;[relax Hpres|apply under,under,here]|apply under,here].
    + eapply decode;[relax Hshift|apply here].
Defined.
Definition below_truth G I T L n (HR:derives G (realizes I T n))
  (HS:derives G (included L T n)) : derives G (invariant I L n).
Proof.
  pose proof (fresh_all G _ HR) as Hreal.
  pose proof (renaming _ _ S HS) as Hsub;rewrite included_rename in Hsub.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply forward.
  - eapply imp_elim;[eapply imp_elim;[relax Hreal|apply under,under,here]|apply under,here].
  - eapply use_included;[relax Hsub|apply under,here|apply here].
Defined.
Definition induction G p I L n (HI:bounded I) (HL:derives G (least p L n))
  (HP:derives G (preservation p I n)) : derives G (invariant I L n).
Proof.
  pose proof (renaming _ _ S HL) as HL0;rewrite least_rename in HL0.
  pose proof (renaming _ _ S HP) as HP0;rewrite preservation_rename in HP0.
  eapply ex_elim;[exact (separation G I n HI)|].
  unfold shift_formula;rewrite invariant_rename.
  eapply below_truth.
  - eapply and_right;apply here.
  - eapply below_included;[apply under;exact HL0|eapply and_left;apply here|].
    eapply table_closed;[eapply and_right;apply here|apply under;exact HP0].
Defined.
End ArithmeticFiniteRelationInduction.
Print Assumptions ArithmeticFiniteRelationInduction.table_closed.
Print Assumptions ArithmeticFiniteRelationInduction.induction.
