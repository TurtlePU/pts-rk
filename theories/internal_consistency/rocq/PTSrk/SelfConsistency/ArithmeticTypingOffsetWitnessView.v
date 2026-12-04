(** Bounded existential projection of an actual direct-offset witness. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments ArithmeticOffsetShiftOutputSyntax.
Module ArithmeticTypingOffsetWitnessView.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition view Z S d k t:=exists_block 1 Z
  (fact (up 1 S) (Succ (up 1 Z)) Shift [up 1 k;up 1 d;up 1 t;Var 0]).
Lemma view_rename Z S d k t f : rename_formula f (view Z S d k t)=
  view (rename_term f Z) (rename_term f S) (rename_term f d) (rename_term f k) (rename_term f t).
Proof.
  unfold view;rewrite block_rename,fact_rename;cbn [map rename_term];rewrite !up_rename;reflexivity.
Qed.
Definition introduce G Z S d k t u (HF:derives G (fact S (Succ Z) Shift [k;d;t;u])) :
  derives G (view Z S d k t).
Proof.
  unfold view;eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>u)).
  - intros i Hi;apply reflects;exact (field_bound G _ _ Shift [k;d;t;u] 3 HF).
  - rewrite fact_subst;cbn [map subst_term];rewrite !assign_up;exact HF.
Defined.
Definition project G Z S d n k t (HF:derives G (ArithmeticOffsetShiftOutputSyntax.certificate Z S d n k t)) :
  derives G (view Z S d k t).
Proof.
  eapply ex_elim;[exact HF|];unfold shift_formula;rewrite view_rename.
  eapply introduce;eapply and_right;eapply and_right;apply here.
Defined.
End ArithmeticTypingOffsetWitnessView.
Print Assumptions ArithmeticTypingOffsetWitnessView.project.
