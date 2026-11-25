(** Leaf cases of original Shift functionality, with the input shape recovered
    from the actual clause rather than supplied by a native decoder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCallArguments ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticClauseArguments ArithmeticOperationLeaves ArithmeticShiftVariableFunctionality.
Module ArithmeticShiftLeafSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallArguments.ArithmeticCallArguments
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticOperationLeaves.ArithmeticOperationLeaves ArithmeticShiftVariableFunctionality.ArithmeticShiftVariableFunctionality.
Definition sort_step G W T k x u v (HL:derives G (model W T (Succ W)))
  (HK:derives G (fact T (Succ W) Shift [k;x;v])) :
  branch shift_sort G W T (Succ W) (invoke Shift [k;x;u]) (Eq u v).
Proof.
  unfold branch.
  pose proof (push 3 W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 W G _ HK) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  match goal with |-derives ?C _ =>
    pose proof (argument C shift_sort T (Succ W) Shift
      [Var 0;unary TSort (Var 1);unary TSort (Var 1)] [k;x;u] 0 eq_refl (here _ _)) as Hcut;
    pose proof (argument C shift_sort T (Succ W) Shift
      [Var 0;unary TSort (Var 1);unary TSort (Var 1)] [k;x;u] 1 eq_refl (here _ _)) as Hinput;
    pose proof (argument C shift_sort T (Succ W) Shift
      [Var 0;unary TSort (Var 1);unary TSort (Var 1)] [k;x;u] 2 eq_refl (here _ _)) as Houtput;
    assert (Hother:derives C (fact (up 3 T) (Succ (up 3 W)) Shift [Var 0;unary TSort (Var 1);up 3 v]))
      by (eapply three_equal;[apply symmetry;exact Hcut|apply symmetry;exact Hinput|apply eq_reflexivity|apply under;exact Hfact]);
    assert (HE:derives C (Eq (up 3 v) (unary TSort (Var 1))))
      by (eapply shift_sort_value;[apply under;exact Hmodel|exact Hother])
  end.
  eapply transitivity;[apply symmetry;exact Houtput|apply symmetry;exact HE].
Defined.
Definition variable_step c out G W T k x u v
  (EH:head c=invoke Shift [Var 0;unary TVar (Var 1);out])
  (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Shift [k;x;u]))
  (HK:derives G (fact T (Succ W) Shift [k;x;v])) :
  branch c G W T (Succ W) (invoke Shift [k;x;u]) (Eq u v).
Proof.
  unfold branch.
  pose proof (push (local_count c) W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push (local_count c) W G _ HF) as Hfirst;unfold raise in Hfirst;rewrite fact_rename in Hfirst;cbn [map] in Hfirst.
  pose proof (push (local_count c) W G _ HK) as Hsecond;unfold raise in Hsecond;rewrite fact_rename in Hsecond;cbn [map] in Hsecond.
  match goal with |-derives ?C _ =>
    pose proof (argument C c T (Succ W) Shift [Var 0;unary TVar (Var 1);out] [k;x;u] 0 EH (here _ _)) as Hcut;
    pose proof (argument C c T (Succ W) Shift [Var 0;unary TVar (Var 1);out] [k;x;u] 1 EH (here _ _)) as Hinput;
    assert (Hf1:derives C (fact (up (local_count c) T) (Succ (up (local_count c) W)) Shift
      [Var 0;unary TVar (Var 1);up (local_count c) u]))
      by (eapply three_equal;[apply symmetry;exact Hcut|apply symmetry;exact Hinput|apply eq_reflexivity|apply under;exact Hfirst]);
    assert (Hf2:derives C (fact (up (local_count c) T) (Succ (up (local_count c) W)) Shift
      [Var 0;unary TVar (Var 1);up (local_count c) v]))
      by (eapply three_equal;[apply symmetry;exact Hcut|apply symmetry;exact Hinput|apply eq_reflexivity|apply under;exact Hsecond])
  end.
  eapply variable_unique;[apply under;exact Hmodel|exact Hf1|exact Hf2].
Defined.
End ArithmeticShiftLeafSteps.
Print Assumptions ArithmeticShiftLeafSteps.sort_step.
Print Assumptions ArithmeticShiftLeafSteps.variable_step.
