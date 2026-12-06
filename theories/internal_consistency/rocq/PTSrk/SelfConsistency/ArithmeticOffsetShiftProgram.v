(** Direct finite offset-renaming graph. Its six original syntax shapes
    use only original Natural facts and arithmetic index addition. This auxiliary
    graph changes no original syntax, typing or Shift rule. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticFiniteLeastRelation ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
  ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors.
Module ArithmeticOffsetShiftProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition query k d t u:=invoke Shift [k;d;t;u].
Definition sort_rule:=Rule
 {|head:=query (Var 0) (Var 1) (unary TSort (Var 2)) (unary TSort (Var 2));
   premises:=[invoke Natural [Var 2;Var 3]];guards:=[]|} 0.
Definition below_rule:=Rule
 {|head:=query (Var 0) (Var 1) (unary TVar (Var 2)) (unary TVar (Var 2));
   premises:=[invoke Natural [Var 2;Var 3]];guards:=[LessEq (Succ (Var 3)) (Var 0)]|} 0.
Definition above_rule:=Rule
 {|head:=query (Var 0) (Var 1) (unary TVar (Var 2)) (unary TVar (Var 4));
   premises:=[invoke Natural [Var 2;Var 3];invoke Natural [Var 4;Add (Var 3) (Var 1)]];
   guards:=[LessEq (Var 0) (Var 3)]|} 0.
Definition node_rule q:=Rule
 {|head:=query (Var 0) (Var 1) (binary (tag q) (Var 2) (Var 3)) (binary (tag q) (Var 4) (Var 5));
   premises:=[query (Var 0) (Var 1) (Var 2) (Var 4);query (next q (Var 0)) (Var 1) (Var 3) (Var 5)];guards:=[]|} 2.
Definition program:=[sort_rule;below_rule;above_rule;node_rule PiNode;node_rule LamNode;node_rule AppNode].
Definition model V R m T n:=least (operator program (shift_term V) (shift_term R) (shift_term m)) T n.
Definition fact T n k d t u:=ArithmeticCheckerFacts.fact T n Shift [k;d;t;u].
Lemma query_rename k d t u f : rename_term f (query k d t u)=query (rename_term f k) (rename_term f d) (rename_term f t) (rename_term f u).
Proof. unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma query_subst k d t u s : subst_term s (query k d t u)=query (subst_term s k) (subst_term s d) (subst_term s t) (subst_term s u).
Proof. reflexivity. Qed.
Lemma model_rename V R m T n f : rename_formula f (model V R m T n)=
  model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f n).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V R m T n s : subst_formula s (model V R m T n)=
  model (subst_term s V) (subst_term s R) (subst_term s m) (subst_term s T) (subst_term s n).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma model_bounded V R m T n : bounded (model V R m T n).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma fact_rename T n k d t u f : rename_formula f (fact T n k d t u)=
 fact (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f d) (rename_term f t) (rename_term f u).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst T n k d t u s : subst_formula s (fact T n k d t u)=
 fact (subst_term s T) (subst_term s n) (subst_term s k) (subst_term s d) (subst_term s t) (subst_term s u).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma fact_bounded T n k d t u : bounded (fact T n k d t u).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition cases G V R m T n k d t u A
 (D:branches program G V R m T n (query k d t u) A)
 (HM:derives G (model V R m T n)) (HF:derives G (fact T n k d t u)) : derives G A.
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
End ArithmeticOffsetShiftProgram.
Print Assumptions ArithmeticOffsetShiftProgram.exists_model.
Print Assumptions ArithmeticOffsetShiftProgram.cases.
