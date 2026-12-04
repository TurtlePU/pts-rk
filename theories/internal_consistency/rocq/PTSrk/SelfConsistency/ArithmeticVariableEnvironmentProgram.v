(** Consecutive variable lists. At offset i, the newest entry encodes i;
    its parent starts at Succ i. This is a separate auxiliary finite graph. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticFiniteLeastRelation ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
  ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases.
Module ArithmeticVariableEnvironmentProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Definition query n E:=invoke Context [n;E].
Definition empty_rule:=Rule {|head:=query (Var 0) (atom GEmpty);premises:=[];guards:=[]|} 0.
Definition extension_rule:=Rule
  {|head:=query (Var 0) (binary GExtend (Var 1) (unary TVar (Var 2)));
    premises:=[query (Succ (Var 0)) (Var 1);invoke Natural [Var 2;Var 0]];guards:=[]|} 1.
Definition program:=[empty_rule;extension_rule].
Definition model V R m T n:=least (operator (program) (shift_term V) (shift_term R) (shift_term m)) T n.
Definition fact T d n E:=ArithmeticCheckerFacts.fact T d Context [n;E].
Lemma query_rename n E f : rename_term f (query n E)=query (rename_term f n) (rename_term f E).
Proof. unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma query_subst n E s : subst_term s (query n E)=query (subst_term s n) (subst_term s E).
Proof. reflexivity. Qed.
Lemma model_rename V R m T n f : rename_formula f (model V R m T n)=
  model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f n).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V R m T n s : subst_formula s (model V R m T n)=
  model (subst_term s V) (subst_term s R) (subst_term s m) (subst_term s T) (subst_term s n).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma model_bounded V R m T n : bounded (model V R m T n).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma fact_rename T d n E f : rename_formula f (fact T d n E)=
  fact (rename_term f T) (rename_term f d) (rename_term f n) (rename_term f E).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst T d n E s : subst_formula s (fact T d n E)=
  fact (subst_term s T) (subst_term s d) (subst_term s n) (subst_term s E).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma fact_bounded T d n E : bounded (fact T d n E).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition cases G V R m T d n E A
  (D:branches (program) G V R m T d (query n E) A)
  (HM:derives G (model V R m T d)) (HF:derives G (fact T d n E)) : derives G A.
Proof. eapply run;[exact D|].
  eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
Definition exists_model G V R m n : derives G (BEx (capacity n)
  (model (shift_term V) (shift_term R) (shift_term m) (Var 0) (shift_term n))).
Proof.
  pose proof (ArithmeticFiniteLeastRelation.construct_least G
    (operator (program) (shift_term V) (shift_term R) (shift_term m)) n
    (operator_bounded _ _ _ _)) as H.
  unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
End ArithmeticVariableEnvironmentProgram.
Print Assumptions ArithmeticVariableEnvironmentProgram.exists_model.
Print Assumptions ArithmeticVariableEnvironmentProgram.cases.
