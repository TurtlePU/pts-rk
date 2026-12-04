(** Counted standard reduction on annotated raw term codes. The only external
    premise is an actual counted head path; the three structural clauses retain
    both fields, including lambda annotations. This finite auxiliary graph is
    not a new PTS rule or a normalization assumption. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
 ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction ArithmeticHeadPathProgram.
Module ArithmeticStandardProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Definition query n t j u:=invoke Context [n;t;j;u].
Definition leaf tag:=Rule {|head:=query (Var 0) (Var 1) (Var 2) (unary tag (Var 3));
 premises:=[ArithmeticHeadPathProgram.query (Var 0) (Var 1) (Var 2) (unary tag (Var 3))];guards:=[]|} 0.
Definition binary_rule tag (binder:bool):=Rule
 {|head:=query (Var 0) (Var 1) (Add (Var 2) (Add (Var 3) (Var 4))) (binary tag (Var 7) (Var 8));
   premises:=[query (Var 0) (Var 5) (Var 3) (Var 7);
     query (if binder then Succ (Var 0) else Var 0) (Var 6) (Var 4) (Var 8);
     ArithmeticHeadPathProgram.query (Var 0) (Var 1) (Var 2) (binary tag (Var 5) (Var 6))];guards:=[]|} 2.
Definition sort_rule:=leaf TSort.
Definition variable_rule:=leaf TVar.
Definition product_rule:=binary_rule TPi true.
Definition lambda_rule:=binary_rule TLam true.
Definition application_rule:=binary_rule TApp false.
Definition program:=[sort_rule;variable_rule;product_rule;lambda_rule;application_rule].
Definition model V T m H:=least (operator program (shift_term V) (shift_term T) (shift_term m)) H (Succ V).
Definition fact V H n t j u:=ArithmeticCheckerFacts.fact H (Succ V) Context [n;t;j;u].
Lemma model_bounded V T m H : bounded (model V T m H).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma model_rename V T m H f : rename_formula f (model V T m H)=
 model (rename_term f V) (rename_term f T) (rename_term f m) (rename_term f H).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V T m H f : subst_formula f (model V T m H)=
 model (subst_term f V) (subst_term f T) (subst_term f m) (subst_term f H).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma fact_bounded V H n t j u : bounded (fact V H n t j u).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma fact_rename V H n t j u f : rename_formula f (fact V H n t j u)=
 fact (rename_term f V) (rename_term f H) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst V H n t j u f : subst_formula f (fact V H n t j u)=
 fact (subst_term f V) (subst_term f H) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition exists_model G V T m : derives G (BEx (capacity (Succ V))
 (model (shift_term V) (shift_term T) (shift_term m) (Var 0))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator program (shift_term V) (shift_term T) (shift_term m))
 (Succ V) (operator_bounded _ _ _ _)) as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
Definition cases G V T m H n t j u A
 (D:branches program G V T m H (Succ V) (query n t j u) A)
 (HM:derives G (model V T m H)) (HF:derives G (fact V H n t j u)) : derives G A.
Proof. eapply run;[exact D|eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]]. Defined.
End ArithmeticStandardProgram.
Print Assumptions ArithmeticStandardProgram.exists_model.
Print Assumptions ArithmeticStandardProgram.cases.
