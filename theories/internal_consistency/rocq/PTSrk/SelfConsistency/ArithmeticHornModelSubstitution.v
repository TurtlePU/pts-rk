(** Parameter substitution for the literal original and relative Horn models.
    Local variables, guards and actual recursive/external premises are retained. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality ArithmeticFormulaActions ArithmeticDigitSubstitution
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticBoundedClauseSyntax ArithmeticPositiveSyntax
  ArithmeticPositiveActions ArithmeticBoundedHornOperator ArithmeticHornOperatorActions ArithmeticGroundHornSyntax
  ArithmeticRelativeHornSyntax ArithmeticPositiveClosureSyntax ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticLeastModelSubstitution.
Module ArithmeticHornModelSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticPositiveActions.ArithmeticPositiveActions ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution.
Lemma witnesses_subst k : forall V p s,substitute s (witnesses k V p)=
  witnesses k (subst_term s V) (substitute (lifts k s) p).
Proof. induction k;intros;cbn [witnesses substitute lifts];[reflexivity|rewrite IHk,lift_shift;reflexivity]. Qed.
Lemma references_fixed ts k s : Forall (fun t=>term_bound t<=k) ts->
  substitute (lifts k s) (references ts)=references ts.
Proof. intro H;induction H;cbn [references substitute subst_formula];[reflexivity|].
  rewrite (lifted_fixed x k s H),IHForall;reflexivity. Qed.
Lemma clause_subst V c s : substitute (lift_subst s) (clause_operator (shift_term V) c)=
  clause_operator (shift_term (subst_term s V)) c.
Proof.
  unfold clause_operator;rewrite witnesses_subst,lift_shift.
  cbn [substitute subst_formula subst_term].
  rewrite (lifted_fixed _ _ _ (head_bound c)).
  pose proof (lifts_after (local_count c) (lift_subst s) 0) as E.
  cbn [lift_subst] in E;rewrite Nat.add_0_r in E;rewrite E.
  unfold tests;rewrite guards_fixed by apply guard_bounds.
  rewrite references_fixed by apply premise_bounds;unfold up;cbn [rename_term];rewrite Nat.add_0_r;reflexivity.
Qed.
Lemma original_operator_subst P V s : substitute (lift_subst s) (operator P (shift_term V))=
  operator P (shift_term (subst_term s V)).
Proof. induction P;cbn [operator substitute subst_formula];[reflexivity|rewrite clause_subst,IHP;reflexivity]. Qed.
Lemma external_subst ts k s R m (HT:Forall (fun t=>term_bound t<=k) ts) :
  subst_formula (lifts k s) (formula_of (references ts) (up k R) (up k m))=
  formula_of (references ts) (up k (subst_term s R)) (up k (subst_term s m)).
Proof. rewrite ArithmeticGroundHornSyntax.references_subst by exact HT;rewrite !lifted_up;reflexivity. Qed.
Lemma relative_rule_subst V R m r s : substitute (lift_subst s)
  (ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.rule_operator (shift_term V) (shift_term R) (shift_term m) r)=
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.rule_operator
    (shift_term (subst_term s V)) (shift_term (subst_term s R)) (shift_term (subst_term s m)) r.
Proof.
  unfold ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.rule_operator;rewrite witnesses_subst,lift_shift.
  cbn [substitute subst_formula subst_term].
  rewrite (lifted_fixed _ _ _ (head_bound (ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.body r))).
  pose proof (lifts_after (local_count (ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.body r)) (lift_subst s) 0) as E.
  cbn [lift_subst] in E;rewrite Nat.add_0_r in E;rewrite E.
  unfold tests;rewrite guards_fixed by apply guard_bounds.
  rewrite references_fixed by apply ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.recursive_bounds.
  rewrite external_subst by apply ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.external_bounds.
  rewrite !lift_shift;unfold up;cbn [rename_term];rewrite Nat.add_0_r;reflexivity.
Qed.
Lemma relative_operator_subst P V R m s : substitute (lift_subst s)
  (ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.operator P (shift_term V) (shift_term R) (shift_term m))=
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.operator P
    (shift_term (subst_term s V)) (shift_term (subst_term s R)) (shift_term (subst_term s m)).
Proof. induction P;cbn [ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.operator substitute subst_formula];
  [reflexivity|rewrite relative_rule_subst,IHP;reflexivity]. Qed.
Lemma original_model_subst V R n s : subst_formula s (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model V R n)=
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.model (subst_term s V) (subst_term s R) (subst_term s n).
Proof. unfold ArithmeticCheckerFacts.ArithmeticCheckerFacts.model;rewrite least_subst,original_operator_subst;reflexivity. Qed.
Lemma hereditary_model_subst V R m T n s : subst_formula s (ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model V R m T n)=
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model (subst_term s V) (subst_term s R) (subst_term s m) (subst_term s T) (subst_term s n).
Proof. unfold ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model;rewrite least_subst,relative_operator_subst;reflexivity. Qed.
Lemma original_model_bounded V R n : bounded (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model V R n).
Proof. apply least_bounded,operator_bounded. Qed.
Lemma hereditary_model_bounded V R m T n : bounded (ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model V R m T n).
Proof. apply least_bounded,ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax.operator_bounded. Qed.
End ArithmeticHornModelSubstitution.
Print Assumptions ArithmeticHornModelSubstitution.original_model_subst.
Print Assumptions ArithmeticHornModelSubstitution.hereditary_model_subst.
