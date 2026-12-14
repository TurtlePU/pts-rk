(** Variable outputs and their numeric index witnesses are recovered from
    the literal Shift clauses; no native decoded variable is supplied. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticGroundHornSyntax ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticConstructorInversion ArithmeticFactTransport ArithmeticShiftIndex ArithmeticShiftIndexViewSyntax.
Module ArithmeticShiftIndexView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning.ArithmeticArgumentPruning
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticConstructorInversion.ArithmeticConstructorInversion ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticShiftIndex.ArithmeticShiftIndex ArithmeticShiftIndexViewSyntax.ArithmeticShiftIndexViewSyntax.
Definition branch_view G above W T k a i u (HM:derives G (model W T (Succ W)))
  (HA:derives G (fact T (Succ W) Natural [a;i]))
  (HF:derives G (fact T (Succ W) Shift [k;unary TVar a;u])) :
  branch (clause above) G W T (Succ W) (invoke Shift [k;unary TVar a;u]) (result W T k i u).
Proof.
  set (l:=locals above).
  pose proof (push l W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push l W G _ HA) as Hinput;unfold raise in Hinput;rewrite fact_rename in Hinput;cbn [map] in Hinput.
  pose proof (push l W G _ HF) as Hshift;unfold raise in Hshift;rewrite fact_rename in Hshift;cbn [map] in Hshift;rewrite unary_rename in Hshift.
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
  eapply introduce;[apply symmetry;exact HO|exact HN|].
  eapply index_action;[apply under;exact Hmodel|apply under;exact Hinput|exact HN|].
  eapply transport;[|apply under;exact Hshift].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HO|exact tt]]].
Defined.
Definition variable_view G W T k a i u (HM:derives G (model W T (Succ W)))
  (HA:derives G (fact T (Succ W) Natural [a;i]))
  (HF:derives G (fact T (Succ W) Shift [k;unary TVar a;u])) : derives G (result W T k i u).
Proof.
  eapply run;[|exact (shift_invert G TVar W T (Succ W) k a u HM HF)].
  split;[exact (branch_view G false W T k a i u HM HA HF)|].
  split;[exact (branch_view G true W T k a i u HM HA HF)|exact tt].
Defined.
End ArithmeticShiftIndexView.
Print Assumptions ArithmeticShiftIndexView.variable_view.
