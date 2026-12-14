(** A finite list of actual original structural counts, all bounded by B.
    Counts are external facts of the existing TermNodes graph; the only new
    guard is the numerical inequality s <= B. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticFiniteLeastRelation ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
  ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases.
Module ArithmeticEnvironmentNodesProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Definition query B E:=invoke Context [B;E].
Definition empty_rule:=Rule {|head:=query (Var 0) (atom GEmpty);premises:=[];guards:=[]|} 0.
Definition extension_rule:=Rule
 {|head:=query (Var 0) (binary GExtend (Var 1) (Var 2));
   premises:=[query (Var 0) (Var 1);invoke Context [Var 2;Var 3]];
   guards:=[LessEq (Var 3) (Var 0)]|} 1.
Definition program:=[empty_rule;extension_rule].
Definition model Y C H A:=least (operator program (shift_term Y) (shift_term H) (shift_term (Succ C))) A (Succ Y).
Definition fact Y A B E:=ArithmeticCheckerFacts.fact A (Succ Y) Context [B;E].
Lemma query_rename B E f : rename_term f (query B E)=query (rename_term f B) (rename_term f E).
Proof. unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma query_subst B E f : subst_term f (query B E)=query (subst_term f B) (subst_term f E).
Proof. reflexivity. Qed.
Lemma model_rename Y C H A f : rename_formula f (model Y C H A)=
 model (rename_term f Y) (rename_term f C) (rename_term f H) (rename_term f A).
Proof. unfold model;rewrite least_rename,(operator_rename program Y H (Succ C) f);reflexivity. Qed.
Lemma model_subst Y C H A f : subst_formula f (model Y C H A)=
 model (subst_term f Y) (subst_term f C) (subst_term f H) (subst_term f A).
Proof. unfold model;rewrite least_subst,(relative_operator_subst program Y H (Succ C) f);reflexivity. Qed.
Lemma model_bounded Y C H A : bounded (model Y C H A).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma fact_rename Y A B E f : rename_formula f (fact Y A B E)=
 fact (rename_term f Y) (rename_term f A) (rename_term f B) (rename_term f E).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst Y A B E f : subst_formula f (fact Y A B E)=
 fact (subst_term f Y) (subst_term f A) (subst_term f B) (subst_term f E).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma fact_bounded Y A B E : bounded (fact Y A B E).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition cases G Y C H A B E P
 (D:branches program G Y H (Succ C) A (Succ Y) (query B E) P)
 (HM:derives G (model Y C H A)) (HF:derives G (fact Y A B E)) : derives G P.
Proof. eapply run;[exact D|];eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
Definition exists_model G Y C H : derives G (BEx (capacity (Succ Y))
 (model (shift_term Y) (shift_term C) (shift_term H) (Var 0))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G
 (operator program (shift_term Y) (shift_term H) (shift_term (Succ C))) (Succ Y)
 (operator_bounded _ _ _ _)) as D.
 unfold ArithmeticPositiveActions.insert in D;rewrite (operator_rename program Y H (Succ C) Datatypes.S) in D;exact D.
Defined.
End ArithmeticEnvironmentNodesProgram.
Print Assumptions ArithmeticEnvironmentNodesProgram.exists_model.
