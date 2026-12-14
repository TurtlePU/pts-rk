(** Fixed-height bounds for the ACTUAL variable-case worker and its table.
    The five input bounds are explicit. This is a storage bound, not a claim
    about complete typed normalization or raw history-plan selection. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticFiniteSetActions
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticTypedVariable ArithmeticTermTowerBounds.
Module ArithmeticTypedVariableBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Definition expression w r n E a:=Add w (query Replace [r;n;E;unary TVar a;w]).
Definition template:=expression (Var 0) (Var 1) (Var 2) (Var 3) (Var 4).
Definition table_template:=capacity (Succ template).
Definition worker_height:=height template.
Definition table_height:=height table_template.
Lemma worker_height_exact : worker_height=83.
Proof. reflexivity. Qed.
Lemma table_height_exact : table_height=88.
Proof. reflexivity. Qed.
Lemma expression_subst w r n E a f : subst_term f (expression w r n E a)=
 expression (subst_term f w) (subst_term f r) (subst_term f n) (subst_term f E) (subst_term f a).
Proof. unfold expression,query;cbn [subst_term];rewrite invoke_subst;reflexivity. Qed.
Definition assignment (w r n E a B:term) i:=match i with 0=>w|1=>r|2=>n|3=>E|4=>a|_=>B end.
Lemma instantiate w r n E a B : subst_term (assignment w r n E a B) template=expression w r n E a.
Proof. unfold template;rewrite expression_subst;reflexivity. Qed.
Lemma table_instantiate w r n E a B : subst_term (assignment w r n E a B) table_template=
 capacity (Succ (expression w r n E a)).
Proof. unfold table_template,capacity;cbn [subst_term];rewrite instantiate;reflexivity. Qed.
Definition assignment_bound G w r n E a B
 (HW:derives G (Le w B)) (HR:derives G (Le r B)) (HN:derives G (Le n B))
 (HE:derives G (Le E B)) (HA:derives G (Le a B)) :
 forall i,derives G (Le (assignment w r n E a B i) B).
Proof. intros [|[|[|[|[|i]]]]];cbn [assignment];first [assumption|apply reflexive]. Defined.
Definition worker_budget G Q r n E a B
 (HW:derives G (Le (worker_bound Q) B)) (HR:derives G (Le r B)) (HN:derives G (Le n B))
 (HE:derives G (Le E B)) (HA:derives G (Le a B)) :
 derives G (Le (ArithmeticTypedVariable.limit Q r n E a) (iterate worker_height B)).
Proof.
 pose proof (expression_bound template G (assignment (worker_bound Q) r n E a B) B
  (assignment_bound G _ _ _ _ _ _ HW HR HN HE HA)) as H.
 rewrite instantiate in H;exact H.
Defined.
Definition table_budget G Q r n E a B
 (HW:derives G (Le (worker_bound Q) B)) (HR:derives G (Le r B)) (HN:derives G (Le n B))
 (HE:derives G (Le E B)) (HA:derives G (Le a B)) :
 derives G (Le (capacity (Succ (ArithmeticTypedVariable.limit Q r n E a))) (iterate table_height B)).
Proof.
 pose proof (expression_bound table_template G (assignment (worker_bound Q) r n E a B) B
  (assignment_bound G _ _ _ _ _ _ HW HR HN HE HA)) as H.
 rewrite table_instantiate in H;exact H.
Defined.
End ArithmeticTypedVariableBudget.
Print Assumptions ArithmeticTypedVariableBudget.worker_budget.
Print Assumptions ArithmeticTypedVariableBudget.table_budget.
