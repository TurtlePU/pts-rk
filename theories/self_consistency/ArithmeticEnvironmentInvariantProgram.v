(** One reusable finite-list invariant. Each entry carries a literal external
    binary fact; Normal is an instance. No successful worker or typing premise
    is hidden in either list constructor. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticFiniteLeastRelation ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
  ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases.
Module ArithmeticEnvironmentInvariantProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Definition query n E:=invoke Context [n;E].
Definition empty_rule:=Rule {|head:=query (Var 0) (atom GEmpty);premises:=[];guards:=[]|} 0.
Definition extension_rule op:=Rule
  {|head:=query (Var 0) (binary GExtend (Var 1) (Var 2));
    premises:=[query (Var 0) (Var 1);invoke op [Var 0;Var 2]];guards:=[]|} 1.
Definition program op:=[empty_rule;extension_rule op].
Definition model op V R m T n:=least (operator (program op) (shift_term V) (shift_term R) (shift_term m)) T n.
Definition fact T d n E:=ArithmeticCheckerFacts.fact T d Context [n;E].
Lemma query_rename n E f : rename_term f (query n E)=query (rename_term f n) (rename_term f E).
Proof. unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma query_subst n E s : subst_term s (query n E)=query (subst_term s n) (subst_term s E).
Proof. reflexivity. Qed.
Lemma model_rename op V R m T n f : rename_formula f (model op V R m T n)=
  model op (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f n).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst op V R m T n s : subst_formula s (model op V R m T n)=
  model op (subst_term s V) (subst_term s R) (subst_term s m) (subst_term s T) (subst_term s n).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma model_bounded op V R m T n : bounded (model op V R m T n).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma fact_rename T d n E f : rename_formula f (fact T d n E)=
  fact (rename_term f T) (rename_term f d) (rename_term f n) (rename_term f E).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst T d n E s : subst_formula s (fact T d n E)=
  fact (subst_term s T) (subst_term s d) (subst_term s n) (subst_term s E).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma fact_bounded T d n E : bounded (fact T d n E).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition cases G op V R m T d n E A
  (D:branches (program op) G V R m T d (query n E) A)
  (HM:derives G (model op V R m T d)) (HF:derives G (fact T d n E)) : derives G A.
Proof. eapply run;[exact D|].
  eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
Definition exists_model G op V R m n : derives G (BEx (capacity n)
  (model op (shift_term V) (shift_term R) (shift_term m) (Var 0) (shift_term n))).
Proof.
  pose proof (ArithmeticFiniteLeastRelation.construct_least G
    (operator (program op) (shift_term V) (shift_term R) (shift_term m)) n
    (operator_bounded _ _ _ _)) as H.
  unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
End ArithmeticEnvironmentInvariantProgram.
Print Assumptions ArithmeticEnvironmentInvariantProgram.exists_model.
Print Assumptions ArithmeticEnvironmentInvariantProgram.cases.
