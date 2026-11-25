(** One-step Horn reasoning with different premise and conclusion predicates.
    Concrete rule inversions can use accepted premise facts directly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaSubstitution ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHornProofs
  ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax
  ArithmeticPositiveSyntax ArithmeticBoundedHornOperator ArithmeticPositiveInterpretation
  ArithmeticHornPredicateSyntax ArithmeticHornPredicateSoundness.
Module ArithmeticHornConsequence.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticPositiveInterpretation.ArithmeticPositiveInterpretation
  ArithmeticHornPredicateSyntax.ArithmeticHornPredicateSyntax ArithmeticHornPredicateSoundness.ArithmeticHornPredicateSoundness.
Definition local_consequence I J c := Imp (tests c) (Imp (values J (premises c)) (inst (head c) I)).
Definition clause_consequence I J c := ArithmeticQuantifierBlocks.alls (local_count c)
  (local_consequence (parameters (local_count c) I) (parameters (local_count c) J) c).
Definition program_consequence I J P := formulas (map (clause_consequence I J) P).
Definition consequence p I J n := before (Imp (interpret p (insert J) (shift_term n)) I) n.
Lemma clause_rename I J c f : rename_formula f (clause_consequence I J c)=
  clause_consequence (rename_formula (lift_rename f) I) (rename_formula (lift_rename f) J) c.
Proof.
  unfold clause_consequence;rewrite alls_rename;unfold local_consequence;cbn [rename_formula].
  rewrite values_rename by apply premise_bounds.
  rewrite renamed_instance,parameters_rename,(local_term _ _ f (head_bound c)).
  unfold tests;rewrite tests_fixed by apply guard_bounds;reflexivity.
Qed.
Lemma program_rename I J P f : rename_formula f (program_consequence I J P)=
  program_consequence (rename_formula (lift_rename f) I) (rename_formula (lift_rename f) J) P.
Proof. induction P;cbn [program_consequence formulas map rename_formula rename_term];[reflexivity|].
  rewrite clause_rename;f_equal;exact IHP. Qed.
Definition clause_apply G I J c V n (HL:derives G (clause_consequence I J c))
  (HC:derives G (interpret (clause_operator V c) J n)) : derives G (inst (Var 0) I).
Proof.
  pose proof (fresh_unbounded (local_count c) V G _ HL) as Hlaw.
  unfold clause_operator in HC;rewrite witness_interpret in HC.
  eapply eliminate;[|exact HC];rewrite raised_instance.
  eapply eq_subst with (s:=head c);[eapply and_left;apply here|].
  eapply imp_elim.
  - eapply imp_elim;[apply under;exact Hlaw|eapply and_left;eapply and_right;apply here].
  - eapply reference_properties;eapply and_right;eapply and_right;apply here.
Defined.
Definition program_apply P : forall G I J V n,derives G (program_consequence I J P)->
  derives G (interpret (operator P V) J n)->derives G (inst (Var 0) I).
Proof.
  induction P as [|c P IH];intros G I J V n HL HC;[apply false_elim;exact HC|].
  eapply or_elim;[exact HC| |].
  - eapply clause_apply;[apply under;eapply and_left;exact HL|apply here].
  - eapply IH;[apply under;eapply and_right;exact HL|apply here].
Defined.
Definition derive_consequence G P I J V n (HL:derives G (program_consequence I J P)) :
  derives G (consequence (operator P (shift_term V)) I J n).
Proof.
  pose proof (renaming _ _ S HL) as Hlaw;rewrite program_rename in Hlaw.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (instantiate_lift_shift I)) end.
  eapply program_apply;[relax Hlaw|apply here].
Defined.
End ArithmeticHornConsequence.
Print Assumptions ArithmeticHornConsequence.derive_consequence.
