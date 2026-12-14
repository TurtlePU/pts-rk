(** Positive finite relation on pairs of captured environments. Regular entries shift at the current cutoff; a selected entry pairs the argument with the cutoff variable. *)
From Stdlib Require Import Lia Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticRelativeHornConstruction ArithmeticLocalAssignments ArithmeticHornInstanceSyntax ArithmeticBinaryConstructors ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticArgumentPruning StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticFiniteLeastRelation ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
  ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases.
Module ArithmeticFusedIndexedNestedRelation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation var:=(unary TVar).
Definition query j w E F:=invoke Context [j;w;E;F].
Definition nil_rule:=Rule {|head:=query (Var 0) (Var 1) (atom GEmpty) (atom GEmpty);premises:=[];guards:=[]|} 0.
Definition shift_rule:=Rule {|head:=query (Var 0) (Var 1) (ext (Var 2) (Var 4)) (ext (Var 3) (Var 5));
 premises:=[query (Var 0) (Var 1) (Var 2) (Var 3);invoke Shift [Var 0;Var 4;Var 5]];guards:=[]|} 1.
Definition hole_rule:=Rule {|head:=query (Var 0) (Var 1) (ext (Var 2) (Var 1)) (ext (Var 3) (var (Var 4)));
 premises:=[query (Var 0) (Var 1) (Var 2) (Var 3);invoke Natural [Var 4;Var 0]];guards:=[]|} 1.
Definition program:=[nil_rule;shift_rule;hole_rule].
Definition model V R m T n:=least (operator (program) (shift_term V) (shift_term R) (shift_term m)) T n.
Definition fact T d j w E F:=ArithmeticCheckerFacts.fact T d Context [j;w;E;F].
Lemma query_rename j w E F f : rename_term f (query j w E F)=query (rename_term f j) (rename_term f w) (rename_term f E) (rename_term f F).
Proof. unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma query_subst j w E F s : subst_term s (query j w E F)=query (subst_term s j) (subst_term s w) (subst_term s E) (subst_term s F).
Proof. reflexivity. Qed.
Lemma model_rename V R m T n f : rename_formula f (model V R m T n)=
  model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f n).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V R m T n s : subst_formula s (model V R m T n)=
  model (subst_term s V) (subst_term s R) (subst_term s m) (subst_term s T) (subst_term s n).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma model_bounded V R m T n : bounded (model V R m T n).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma fact_rename T d j w E F f : rename_formula f (fact T d j w E F)=
  fact (rename_term f T) (rename_term f d) (rename_term f j) (rename_term f w) (rename_term f E) (rename_term f F).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst T d j w E F s : subst_formula s (fact T d j w E F)=
  fact (subst_term s T) (subst_term s d) (subst_term s j) (subst_term s w) (subst_term s E) (subst_term s F).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma fact_bounded T d j w E F : bounded (fact T d j w E F).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition cases G V R m T d j w E F A
  (D:branches program G V R m T d (query j w E F) A)
  (HM:derives G (model V R m T d)) (HF:derives G (fact T d j w E F)) : derives G A.
Proof. eapply run;[exact D|]. eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
Definition exists_model G V R m n : derives G (BEx (capacity n)
  (model (shift_term V) (shift_term R) (shift_term m) (Var 0) (shift_term n))).
Proof.
  pose proof (ArithmeticFiniteLeastRelation.construct_least G
    (operator (program) (shift_term V) (shift_term R) (shift_term m)) n
    (operator_bounded _ _ _ _)) as H.
  unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.

Import ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Definition empty G W R d T j w (m:derives G (model W R d T (Succ W)))
 (fit:derives G (Le (query j w (atom GEmpty) (atom GEmpty)) W)):derives G (fact T (Succ W) j w (atom GEmpty) (atom GEmpty)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program nil_rule 0 W R d T (Succ W) (fun i=>nth i [j;w] Zero));
 [reflexivity|exact m| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply successor_monotone;exact fit].
 - intros [|[|z]] hz;try (cbn in hz;exfalso;lia).
   + eapply transitive;[exact (call_field G Context [j;w;(atom GEmpty);(atom GEmpty)] 0)|exact fit].
   + eapply transitive;[exact (call_field G Context [j;w;(atom GEmpty);(atom GEmpty)] 1)|exact fit].
Defined.
Definition regular G W R d T j w E F x h (m:derives G (model W R d T (Succ W)))
 (prior:derives G (fact T (Succ W) j w E F)) (row:derives G (ArithmeticCheckerFacts.fact R d Shift [j;x;h]))
 (fit:derives G (Le (query j w (ext E x) (ext F h)) W)):derives G (fact T (Succ W) j w (ext E x) (ext F h)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program shift_rule 1 W R d T (Succ W) (fun i=>nth i [j;w;E;F;x;h] Zero));
 [reflexivity|exact m| |apply eq_reflexivity|apply eq_reflexivity| | |apply successor_monotone;exact fit].
 - intros [|[|[|[|[|[|z]]]]]] hz;try (cbn in hz;exfalso;lia).
   + eapply transitive;[exact (call_field G Context [j;w;(ext E x);(ext F h)] 0)|exact fit].
   + eapply transitive;[exact (call_field G Context [j;w;(ext E x);(ext F h)] 1)|exact fit].
   + eapply transitive;[apply forget_successor,first_bound|]. eapply transitive;[exact (call_field G Context [j;w;(ext E x);(ext F h)] 2)|exact fit].
   + eapply transitive;[apply forget_successor,first_bound|]. eapply transitive;[exact (call_field G Context [j;w;(ext E x);(ext F h)] 3)|exact fit].
   + eapply transitive;[apply forget_successor,second_bound|]. eapply transitive;[exact (call_field G Context [j;w;(ext E x);(ext F h)] 2)|exact fit].
   + eapply transitive;[apply forget_successor,second_bound|]. eapply transitive;[exact (call_field G Context [j;w;(ext E x);(ext F h)] 3)|exact fit].
 - change (derives G (And (inst (query j w E F) (predicate T (Succ W))) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact prior|apply eq_reflexivity].
 - change (derives G (And (inst (invoke Shift [j;x;h]) (predicate R d)) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact row|apply eq_reflexivity].
Defined.
Definition selected G W R d T j w E F a (m:derives G (model W R d T (Succ W)))
 (prior:derives G (fact T (Succ W) j w E F)) (row:derives G (ArithmeticCheckerFacts.fact R d Natural [a;j]))
 (fit:derives G (Le (query j w (ext E w) (ext F (var a))) W)):derives G (fact T (Succ W) j w (ext E w) (ext F (var a))).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G program hole_rule 2 W R d T (Succ W) (fun i=>nth i [j;w;E;F;a] Zero));
 [reflexivity|exact m| |apply eq_reflexivity|apply eq_reflexivity| | |apply successor_monotone;exact fit].
 - intros [|[|[|[|[|z]]]]] hz;try (cbn in hz;exfalso;lia).
   + eapply transitive;[exact (call_field G Context [j;w;(ext E w);(ext F (var a))] 0)|exact fit].
   + eapply transitive;[exact (call_field G Context [j;w;(ext E w);(ext F (var a))] 1)|exact fit].
   + eapply transitive;[apply forget_successor,first_bound|]. eapply transitive;[exact (call_field G Context [j;w;(ext E w);(ext F (var a))] 2)|exact fit].
   + eapply transitive;[apply forget_successor,first_bound|]. eapply transitive;[exact (call_field G Context [j;w;(ext E w);(ext F (var a))] 3)|exact fit].
   + eapply transitive;[apply forget_successor,ArithmeticPairDeductions.right_bound|]. eapply transitive;[apply forget_successor,second_bound|]. eapply transitive;[exact (call_field G Context [j;w;(ext E w);(ext F (var a))] 3)|exact fit].
 - change (derives G (And (inst (query j w E F) (predicate T (Succ W))) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact prior|apply eq_reflexivity].
 - change (derives G (And (inst (invoke Natural [a;j]) (predicate R d)) (Eq Zero Zero)));rewrite predicate_inst;apply and_intro;[exact row|apply eq_reflexivity].
Defined.
End ArithmeticFusedIndexedNestedRelation.
Print Assumptions ArithmeticFusedIndexedNestedRelation.exists_model.
Print Assumptions ArithmeticFusedIndexedNestedRelation.regular.
Print Assumptions ArithmeticFusedIndexedNestedRelation.selected.
