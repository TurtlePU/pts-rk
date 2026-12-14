(** Finite environment insertion at a de Bruijn cutoff. This pure auxiliary
    relation has two clauses and no external semantic or success premises. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation ArithmeticFiniteSetActions
  ArithmeticBoundedHornOperator ArithmeticHornOperatorActions ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticFiniteComprehension ArithmeticHornPruning ArithmeticHornCases
  ArithmeticGroundHornSyntax ArithmeticGroundClauseConstruction ArithmeticHornClosureLaws ArithmeticLocalAssignments ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.
Module ArithmeticEnvironmentInsertionProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticHornOperatorActions.ArithmeticHornOperatorActions
  ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticFiniteComprehension ArithmeticHornPruning.ArithmeticHornPruning ArithmeticHornCases.ArithmeticHornCases
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticGroundClauseConstruction.ArithmeticGroundClauseConstruction
  ArithmeticHornClosureLaws.ArithmeticHornClosureLaws ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax.
Definition query k E F:=invoke Context [k;E;F].
Definition base_clause:={|head:=query Zero (Var 0) (binary GExtend (Var 0) (Var 1));premises:=[];guards:=[]|}.
Definition step_clause:={|head:=query (Succ (Var 0)) (binary GExtend (Var 1) (Var 3)) (binary GExtend (Var 2) (Var 3));
  premises:=[query (Var 0) (Var 1) (Var 2)];guards:=[]|}.
Definition program:=[base_clause;step_clause].
Definition model V T n:=least (operator program (shift_term V)) T n.
Definition fact T n k E F:=ArithmeticCheckerFacts.fact T n Context [k;E;F].
Lemma query_rename k E F f : rename_term f (query k E F)=query (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma query_subst k E F s : subst_term s (query k E F)=query (subst_term s k) (subst_term s E) (subst_term s F).
Proof. reflexivity. Qed.
Lemma model_bounded V T n : bounded (model V T n).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma model_rename V T n f : rename_formula f (model V T n)=model (rename_term f V) (rename_term f T) (rename_term f n).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma model_subst V T n s : subst_formula s (model V T n)=model (subst_term s V) (subst_term s T) (subst_term s n).
Proof. unfold model;rewrite ArithmeticLeastModelSubstitution.least_subst,original_operator_subst;reflexivity. Qed.
Lemma fact_bounded T n k E F : bounded (fact T n k E F).
Proof. apply ArithmeticCheckerFacts.fact_bounded. Qed.
Lemma fact_rename T n k E F f : rename_formula f (fact T n k E F)=
  fact (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f E) (rename_term f F).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma fact_subst T n k E F s : subst_formula s (fact T n k E F)=
  fact (subst_term s T) (subst_term s n) (subst_term s k) (subst_term s E) (subst_term s F).
Proof. unfold fact;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Definition exists_model G V n : derives G (BEx (capacity n) (model (shift_term V) (Var 0) (shift_term n))).
Proof.
  pose proof (construct_least G (operator program (shift_term V)) n (operator_bounded program (shift_term V))) as H.
  unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
Definition cases G V T n k E F A (D:branches program G V T n (query k E F) A)
  (HM:derives G (model V T n)) (HF:derives G (fact T n k E F)) : derives G A.
Proof. eapply run;[exact D|eapply member_instance;[exact HM|eapply and_left;exact HF|eapply and_right;exact HF]]. Defined.
Definition instance G c j V T n a t (HJ:nth_error program j=Some c) (HM:derives G (model V T n))
  (HB:forall i,i<local_count c->derives G (Le (a i) V))
  (HE:derives G (Eq (subst_term (assign (local_count c) a) (head c)) t))
  (HG:derives G (subst_formula (assign (local_count c) a) (tests c)))
  (HP:derives G (values (predicate T n) (map (subst_term (assign (local_count c) a)) (premises c))))
  (HT:derives G (Le (Succ t) n)) : derives G (And (Le (Succ t) n) (ArithmeticFiniteComprehension.member T t)).
Proof.
  pose proof (program_instance G program c j V T n a t HJ HB HE HG HP) as D.
  unfold program_at in D;rewrite instance_formula in D.
  apply and_intro;[exact HT|].
  eapply imp_elim;[eapply use_closed;[apply least_closed;exact HM|exact HT]|exact D].
Defined.
End ArithmeticEnvironmentInsertionProgram.
Print Assumptions ArithmeticEnvironmentInsertionProgram.exists_model.
Print Assumptions ArithmeticEnvironmentInsertionProgram.instance.
