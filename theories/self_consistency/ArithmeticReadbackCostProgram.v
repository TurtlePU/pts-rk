(** Exact expansion count of raw normal and atomic readback scripts. The
    seven clauses mirror the existing serialization, including cost zero for
    the atomic wrapper and one for NExpand. Weak-witness fields are ignored by
    this measure; their validity is supplied by the ORIGINAL readback relation.
    The unused external table parameters permit the shared finite-model API. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
 ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction.
Module ArithmeticReadbackCostProgram.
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
Definition slot (normal:bool):=if normal then Scope else Context.
Definition query normal d j:=invoke (slot normal) [d;j].
Definition atomic_rule:=Rule {|head:=query true (unary CVar (Var 0)) (Var 1);
 premises:=[query false (Var 0) (Var 1)];guards:=[]|} 1.
Definition node_rule normal first tag:=Rule
 {|head:=query normal (binary tag (Var 0) (Var 1)) (Add (Var 2) (Var 3));
   premises:=[query first (Var 0) (Var 2);query true (Var 1) (Var 3)];guards:=[]|} 2.
Definition lambda_rule:=node_rule true true CAbstraction.
Definition expansion_rule:=Rule {|head:=query true (binary CConversion (Var 0) (Var 1)) (Succ (Var 2));
 premises:=[query true (Var 1) (Var 2)];guards:=[]|} 1.
Definition leaf_rule tag:=Rule {|head:=query false (atom tag) Zero;premises:=[];guards:=[]|} 0.
Definition sort_rule:=leaf_rule TSort.
Definition variable_rule:=leaf_rule TVar.
Definition product_rule:=node_rule false true TPi.
Definition application_rule:=node_rule false false TApp.
Definition program:=[atomic_rule;lambda_rule;expansion_rule;sort_rule;variable_rule;product_rule;application_rule].
Definition selected (normal:bool):=if normal then [atomic_rule;lambda_rule;expansion_rule]
 else [sort_rule;variable_rule;product_rule;application_rule].
Definition model V T m H:=least (operator program (shift_term V) (shift_term T) (shift_term m)) H (Succ V).
Definition fact V H normal d j:=ArithmeticCheckerFacts.fact H (Succ V) (slot normal) [d;j].
Lemma model_bounded V T m H : bounded (model V T m H).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma model_rename V T m H f : rename_formula f (model V T m H)=
 model (rename_term f V) (rename_term f T) (rename_term f m) (rename_term f H).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V T m H f : subst_formula f (model V T m H)=
 model (subst_term f V) (subst_term f T) (subst_term f m) (subst_term f H).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma fact_bounded V H normal d j : bounded (fact V H normal d j).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma fact_rename V H normal d j f : rename_formula f (fact V H normal d j)=
 fact (rename_term f V) (rename_term f H) normal (rename_term f d) (rename_term f j).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst V H normal d j f : subst_formula f (fact V H normal d j)=
 fact (subst_term f V) (subst_term f H) normal (subst_term f d) (subst_term f j).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition exists_model G V T m : derives G (BEx (capacity (Succ V))
 (model (shift_term V) (shift_term T) (shift_term m) (Var 0))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G (operator program (shift_term V) (shift_term T) (shift_term m))
 (Succ V) (operator_bounded _ _ _ _)) as H.
 unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
Definition selection normal : plan (slot normal) program (selected normal).
Proof. destruct normal;unfold program,selected;
 ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.build_selection. Defined.
Definition cases G normal V T m H d j A
 (D:branches (selected normal) G V T m H (Succ V) (query normal d j) A)
 (HM:derives G (model V T m H)) (HF:derives G (fact V H normal d j)) : derives G A.
Proof. eapply run;[exact D|]. eapply prune;[apply selection|].
 eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
End ArithmeticReadbackCostProgram.
Print Assumptions ArithmeticReadbackCostProgram.exists_model.
Print Assumptions ArithmeticReadbackCostProgram.cases.
