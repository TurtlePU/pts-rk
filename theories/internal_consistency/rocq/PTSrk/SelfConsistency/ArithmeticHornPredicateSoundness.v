(** Transfer actual original clause-preservation deductions to bounded positive
    relation induction. This reuses concrete checker proofs, not native truth. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaSubstitution ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHornProofs
  ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticClauseRenaming ArithmeticPositiveSyntax
  ArithmeticBoundedHornOperator ArithmeticPositiveInterpretation ArithmeticFiniteRelationInduction ArithmeticHornPredicateSyntax.
Module ArithmeticHornPredicateSoundness.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
  ArithmeticPositiveInterpretation.ArithmeticPositiveInterpretation ArithmeticFiniteRelationInduction.ArithmeticFiniteRelationInduction
  ArithmeticHornPredicateSyntax.ArithmeticHornPredicateSyntax.
Lemma raised_instance k I : raise k (inst (Var 0) I)=inst (Var k) (parameters k I).
Proof. unfold raise;rewrite renamed_instance;cbn [rename_term];rewrite Nat.add_0_r;reflexivity. Qed.
Definition clause_apply G I c V n (HL:derives G (clause_law I c))
  (HC:derives G (interpret (clause_operator V c) I n)) : derives G (inst (Var 0) I).
Proof.
  pose proof (fresh_unbounded (local_count c) V G _ HL) as Hlaw.
  unfold clause_operator in HC;rewrite witness_interpret in HC.
  eapply eliminate;[|exact HC].
  rewrite raised_instance.
  eapply eq_subst with (s:=head c).
  - eapply and_left;apply here.
  - eapply imp_elim.
    + eapply imp_elim;[apply under;exact Hlaw|eapply and_left;eapply and_right;apply here].
    + eapply reference_properties;eapply and_right;eapply and_right;apply here.
Defined.
Definition program_apply P : forall G I V n,derives G (program_law I P)->
  derives G (interpret (operator P V) I n)->derives G (inst (Var 0) I).
Proof.
  induction P as [|c P IH];intros G I V n HL HC;[apply false_elim;exact HC|].
  eapply or_elim;[exact HC| |].
  - eapply clause_apply;[apply under;eapply and_left;exact HL|apply here].
  - eapply IH;[apply under;eapply and_right;exact HL|apply here].
Defined.
Definition preserve G P I V n (HL:derives G (program_law I P)) :
  derives G (preservation (operator P (shift_term V)) I n).
Proof.
  pose proof (renaming _ _ S HL) as Hlaw;rewrite program_rename in Hlaw.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _=>
    refine (eq_rect _ (fun A=>derives C A) _ _ (instantiate_lift_shift I)) end.
  eapply program_apply;[relax Hlaw|apply here].
Defined.
End ArithmeticHornPredicateSoundness.
Print Assumptions ArithmeticHornPredicateSoundness.preserve.
