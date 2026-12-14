(** Readback traces with explicit padded bounds on every source, target,
    context length and weak witness. Certificates have a separate carrier.
    Leaves and weak steps are guarded facts of the EXISTING normal table;
    the seven structural clauses preserve both annotated fields. Existence
    of this finite auxiliary graph is not trace coverage or normalization. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticPairEnvelope
 ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
 ArithmeticFiniteLeastRelation ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornConstruction.
Module ArithmeticReadbackTraceProgram.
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
Definition query normal e n t d u:=invoke (slot normal) [e;n;t;d;u].
Definition envelope_guard e x:=LessEq (Add x (ArithmeticTreeCodes.ArithmeticTreeCodes.numeral 16)) (Exp e).
Definition root_guards e n t u:=[envelope_guard e n;
 envelope_guard e t;envelope_guard e u].
Definition atomic_rule:=Rule
 {|head:=query true (Var 0) (Var 1) (Var 2) (unary CVar (Var 3)) (Var 4);
 premises:=[query false (Var 0) (Var 1) (Var 2) (Var 3) (Var 4)];
 guards:=root_guards (Var 0) (Var 1) (Var 2) (Var 4)|} 1.
Definition node_rule normal first term_tag cert_tag (binder:bool):=Rule
 {|head:=query normal (Var 0) (Var 1) (binary term_tag (Var 2) (Var 3))
   (binary cert_tag (Var 4) (Var 5)) (binary term_tag (Var 6) (Var 7));
 premises:=[query first (Var 0) (Var 1) (Var 2) (Var 4) (Var 6);
  query true (Var 0) (if binder then Succ (Var 1) else Var 1) (Var 3) (Var 5) (Var 7)];
 guards:=root_guards (Var 0) (Var 1) (binary term_tag (Var 2) (Var 3)) (binary term_tag (Var 6) (Var 7))|} 2.
Definition lambda_rule:=node_rule true true TLam CAbstraction true.
Definition expansion_rule:=Rule
 {|head:=query true (Var 0) (Var 1) (Var 2) (binary CConversion (Var 3) (Var 4)) (Var 5);
 premises:=[query true (Var 0) (Var 1) (Var 6) (Var 4) (Var 5);
  ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [Var 1;Var 2;Var 3;Var 6]];
 guards:=root_guards (Var 0) (Var 1) (Var 2) (Var 5) ++
  [envelope_guard (Var 0) (Var 3);
   envelope_guard (Var 0) (Var 6)]|} 1.
Definition leaf_rule tag:=Rule
 {|head:=query false (Var 0) (Var 1) (unary tag (Var 2)) (atom tag) (unary tag (Var 2));
 premises:=[ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA
  [Var 1;unary tag (Var 2);atom tag;unary tag (Var 2)]];
 guards:=root_guards (Var 0) (Var 1) (unary tag (Var 2)) (unary tag (Var 2))|} 0.
Definition sort_rule:=leaf_rule TSort.
Definition variable_rule:=leaf_rule TVar.
Definition product_rule:=node_rule false true TPi TPi true.
Definition application_rule:=node_rule false false TApp TApp false.
Definition program:=[atomic_rule;lambda_rule;expansion_rule;sort_rule;variable_rule;product_rule;application_rule].
Definition selected (normal:bool):=if normal then [atomic_rule;lambda_rule;expansion_rule]
 else [sort_rule;variable_rule;product_rule;application_rule].
Definition model V T m H:=least (operator program (shift_term V) (shift_term T) (shift_term m)) H (Succ V).
Definition fact V H normal e n t d u:=ArithmeticCheckerFacts.fact H (Succ V) (slot normal) [e;n;t;d;u].
Lemma model_bounded V T m H : bounded (model V T m H).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma model_rename V T m H f : rename_formula f (model V T m H)=
 model (rename_term f V) (rename_term f T) (rename_term f m) (rename_term f H).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V T m H f : subst_formula f (model V T m H)=
 model (subst_term f V) (subst_term f T) (subst_term f m) (subst_term f H).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma fact_bounded V H normal e n t d u : bounded (fact V H normal e n t d u).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma fact_rename V H normal e n t d u f : rename_formula f (fact V H normal e n t d u)=
 fact (rename_term f V) (rename_term f H) normal (rename_term f e) (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst V H normal e n t d u f : subst_formula f (fact V H normal e n t d u)=
 fact (subst_term f V) (subst_term f H) normal (subst_term f e) (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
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
Definition cases G normal V T m H e n t d u A
 (D:branches (selected normal) G V T m H (Succ V) (query normal e n t d u) A)
 (HM:derives G (model V T m H)) (HF:derives G (fact V H normal e n t d u)) : derives G A.
Proof. eapply run;[exact D|]. eapply prune;[apply selection|].
 eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
End ArithmeticReadbackTraceProgram.
Print Assumptions ArithmeticReadbackTraceProgram.exists_model.
Print Assumptions ArithmeticReadbackTraceProgram.cases.
