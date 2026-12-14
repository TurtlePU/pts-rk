(** A bounded induction property may retain original relation membership.
    Reading its actual truth table gives both the original guarded fact and
    the concrete induction conclusion, with no extra semantic hypothesis. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticEarlierValidity ArithmeticClauseRenaming
  ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticMembershipInterpretation
  ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticCallSyntax.
Module ArithmeticRememberedInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticEarlierValidity.ArithmeticEarlierValidity ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSets.ArithmeticFiniteSets
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticMembershipInterpretation.ArithmeticMembershipInterpretation
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax.
Definition remember T I:=And (membership T) I.
Lemma remember_bounded T I : bounded I->bounded (remember T I).
Proof. intro H;apply bounded_and;[apply membership_bounded|exact H]. Qed.
Lemma remember_rename T I f : rename_formula (lift_rename f) (remember T I)=
  remember (rename_term f T) (rename_formula (lift_rename f) I).
Proof. unfold remember,membership;cbn [rename_formula];rewrite member_rename,rename_shift;reflexivity. Qed.
Lemma remember_inst T I t : inst t (remember T I)=And (member T t) (inst t I).
Proof. unfold remember;cbn [inst subst_formula];rewrite <-membership_inst;reflexivity. Qed.
Definition extract G I Q n t (HR:derives G (realizes I Q n))
  (HB:derives G (Le (Succ t) n)) (HF:derives G (member Q t)) : derives G (inst t I).
Proof. eapply forward;[exact (use_member G I Q n t HR HB)|exact HF]. Defined.
Definition original_fact G T I Q n op xs (HR:derives G (realizes (remember T I) Q n))
  (HF:derives G (fact Q n op xs)) : derives G (fact T n op xs).
Proof.
  apply and_intro;[eapply and_left;exact HF|].
  pose proof (extract G _ Q n (invoke op xs) HR (and_left _ _ _ HF) (and_right _ _ _ HF)) as H.
  rewrite remember_inst in H;exact (and_left _ _ _ H).
Defined.
Definition conclusion G T I Q n op xs (HR:derives G (realizes (remember T I) Q n))
  (HF:derives G (fact Q n op xs)) : derives G (inst (invoke op xs) I).
Proof.
  pose proof (extract G _ Q n (invoke op xs) HR (and_left _ _ _ HF) (and_right _ _ _ HF)) as H.
  rewrite remember_inst in H;exact (and_right _ _ _ H).
Defined.
End ArithmeticRememberedInvariant.
Print Assumptions ArithmeticRememberedInvariant.original_fact.
Print Assumptions ArithmeticRememberedInvariant.conclusion.
