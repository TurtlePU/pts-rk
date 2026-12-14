(** A supplied original variable Shift has a bounded variable output.
    Its code is obtained from the actual output Natural premise of the clause. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticArgumentPruning ArithmeticCheckerProgram
  ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticConstructorInversion
  ArithmeticShiftIndex ArithmeticWitnessAssignments.
Module ArithmeticShiftVariableShape.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticConstructorInversion.ArithmeticConstructorInversion ArithmeticShiftIndex.ArithmeticShiftIndex.
Definition point u a:=Eq u (unary TVar a).
Definition result W u:=exists_block 1 W (point (up 1 u) (Var 0)).
Lemma point_rename u a f : rename_formula f (point u a)=point (rename_term f u) (rename_term f a).
Proof. unfold point;cbn [rename_formula];rewrite unary_rename;reflexivity. Qed.
Lemma point_subst u a s : subst_formula s (point u a)=point (subst_term s u) (subst_term s a).
Proof. unfold point;cbn [subst_formula];reflexivity. Qed.
Lemma result_rename W u f : rename_formula f (result W u)=result (rename_term f W) (rename_term f u).
Proof. unfold result;rewrite block_rename,point_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma result_bounded W u : bounded (result W u).
Proof. apply exists_bounded;constructor. Qed.
Definition introduce G W u a (HB:derives G (Le a W)) (HE:derives G (point u a)) : derives G (result W u).
Proof.
  unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>a)).
  - intros [|i] Hi;try lia;exact HB.
  - rewrite point_subst;cbn [subst_term];rewrite assign_up;exact HE.
Defined.
Definition branch_view G above W T k a u :
  branch (clause above) G W T (Succ W) (invoke Shift [k;unary TVar a;u]) (result W u).
Proof.
  set (l:=locals above).
  unfold branch;rewrite local_size;fold l;unfold raise;rewrite result_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause above) T (Succ W) Shift
      [Var 0;unary TVar (Var 1);unary TVar (output above)] [k;unary TVar a;u]
      2 ltac:(destruct above;reflexivity) (here _ _)) as HO;
    assert (HN:derives C (fact (up l T) (Succ (up l W)) Natural [output above;value above (Var 2)])) by
      (destruct above;[exact (premise _ shift_above T (Succ W) (invoke Shift [k;unary TVar a;u])
        1 Natural _ ltac:(cbn;lia) eq_refl (here _ _))|
        exact (premise _ shift_below T (Succ W) (invoke Shift [k;unary TVar a;u])
        0 Natural _ ltac:(cbn;lia) eq_refl (here _ _))])
  end.
  rewrite local_size in HO;fold l in HO.
  eapply introduce;[apply reflects;exact (field_bound _ _ _ Natural [output above;value above (Var 2)] 0 HN)|apply symmetry;exact HO].
Defined.
Definition variable_view G W T k a u (HM:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Shift [k;unary TVar a;u])) : derives G (result W u).
Proof.
  eapply run;[|exact (shift_invert G TVar W T (Succ W) k a u HM HF)].
  split;[apply (branch_view _ false)|split;[apply (branch_view _ true)|exact tt]].
Defined.
End ArithmeticShiftVariableShape.
Print Assumptions ArithmeticShiftVariableShape.variable_view.
