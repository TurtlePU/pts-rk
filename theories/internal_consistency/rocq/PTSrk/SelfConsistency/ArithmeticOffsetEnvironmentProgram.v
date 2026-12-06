(** One finite auxiliary graph for pointwise offset renaming and list append.
    Only the mapping extension consults the external offset graph. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticFiniteLeastRelation ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteSetActions
  ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases.
Module ArithmeticOffsetEnvironmentProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.
Definition query k E F:=invoke Context [k;E;F].
Definition empty_rule:=Rule {|head:=query (Var 0) (atom GEmpty) (atom GEmpty);premises:=[];guards:=[]|} 0.
Definition extension_rule:=Rule
  {|head:=query (Var 0) (binary GExtend (Var 1) (Var 3)) (binary GExtend (Var 2) (Var 4));
    premises:=[query (Var 0) (Var 1) (Var 2);invoke Shift [Zero;Var 0;Var 3;Var 4]];guards:=[]|} 1.
Definition map_program:=[empty_rule;extension_rule].
Definition append_query E I F:=invoke Lookup [E;I;F].
Definition append_base:=Rule {|head:=append_query (Var 0) (atom GEmpty) (Var 0);premises:=[];guards:=[]|} 0.
Definition append_step:=Rule
 {|head:=append_query (Var 0) (binary GExtend (Var 1) (Var 3)) (binary GExtend (Var 2) (Var 3));
 premises:=[append_query (Var 0) (Var 1) (Var 2)];guards:=[]|} 1.
Definition append_program:=[append_base;append_step].
Definition program:=map_program++append_program.
Definition selection : plan Context program map_program.
Proof. apply keep,keep;eapply discard;[reflexivity|discriminate|];eapply discard;[reflexivity|discriminate|apply done]. Defined.
Definition append_selection : plan Lookup program append_program.
Proof. eapply discard;[reflexivity|discriminate|];eapply discard;[reflexivity|discriminate|apply keep,keep,done]. Defined.
Definition model V R m T n:=least (operator (program) (shift_term V) (shift_term R) (shift_term m)) T n.
Definition fact T d k E F:=ArithmeticCheckerFacts.fact T d Context [k;E;F].
Lemma query_rename k E F f : rename_term f (query k E F)=query (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma query_subst k E F s : subst_term s (query k E F)=query (subst_term s k) (subst_term s E) (subst_term s F).
Proof. reflexivity. Qed.
Lemma model_rename V R m T n f : rename_formula f (model V R m T n)=
  model (rename_term f V) (rename_term f R) (rename_term f m) (rename_term f T) (rename_term f n).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V R m T n s : subst_formula s (model V R m T n)=
  model (subst_term s V) (subst_term s R) (subst_term s m) (subst_term s T) (subst_term s n).
Proof. unfold model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma model_bounded V R m T n : bounded (model V R m T n).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma fact_rename T d k E F f : rename_formula f (fact T d k E F)=
  fact (rename_term f T) (rename_term f d) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst T d k E F s : subst_formula s (fact T d k E F)=
  fact (subst_term s T) (subst_term s d) (subst_term s k) (subst_term s E) (subst_term s F).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma fact_bounded T d k E F : bounded (fact T d k E F).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Definition cases G V R m T d k E F A
  (D:branches map_program G V R m T d (query k E F) A)
  (HM:derives G (model V R m T d)) (HF:derives G (fact T d k E F)) : derives G A.
Proof. eapply run;[exact D|].
  eapply prune;[apply selection|].
  eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
Definition appended T n E I F:=ArithmeticCheckerFacts.fact T n Lookup [E;I;F].
Lemma append_query_rename E I F f : rename_term f (append_query E I F)=append_query (rename_term f E) (rename_term f I) (rename_term f F).
Proof. unfold append_query;rewrite invoke_rename;reflexivity. Qed.
Lemma append_query_subst E I F f : subst_term f (append_query E I F)=append_query (subst_term f E) (subst_term f I) (subst_term f F).
Proof. reflexivity. Qed.
Lemma appended_bounded T n E I F : bounded (appended T n E I F).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma appended_rename T n E I F f : rename_formula f (appended T n E I F)=appended (rename_term f T) (rename_term f n) (rename_term f E) (rename_term f I) (rename_term f F).
Proof. unfold appended;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma appended_subst T n E I F f : subst_formula f (appended T n E I F)=appended (subst_term f T) (subst_term f n) (subst_term f E) (subst_term f I) (subst_term f F).
Proof. unfold appended;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition append_cases G V R m T n E I F A
 (D:branches append_program G V R m T n (append_query E I F) A)
 (HM:derives G (model V R m T n)) (HF:derives G (appended T n E I F)) : derives G A.
Proof. eapply run;[exact D|].
 eapply prune;[apply append_selection|].
 eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]. Defined.
Definition exists_model G V R m n : derives G (BEx (capacity n)
  (model (shift_term V) (shift_term R) (shift_term m) (Var 0) (shift_term n))).
Proof.
  pose proof (ArithmeticFiniteLeastRelation.construct_least G
    (operator (program) (shift_term V) (shift_term R) (shift_term m)) n
    (operator_bounded _ _ _ _)) as H.
  unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
End ArithmeticOffsetEnvironmentProgram.
Print Assumptions ArithmeticOffsetEnvironmentProgram.exists_model.
Print Assumptions ArithmeticOffsetEnvironmentProgram.cases.
