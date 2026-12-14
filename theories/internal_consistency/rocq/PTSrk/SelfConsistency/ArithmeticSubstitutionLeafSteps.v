(** Sort and variable cases of full substitution functionality. The source
    shape is recovered from the literal accepted head in each case. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCallArguments ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticClauseArguments ArithmeticOperationLeaves ArithmeticSubstitutionVariableFunctionality.
Module ArithmeticSubstitutionLeafSteps.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallArguments.ArithmeticCallArguments
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticOperationLeaves.ArithmeticOperationLeaves ArithmeticSubstitutionVariableFunctionality.ArithmeticSubstitutionVariableFunctionality.
Definition sort_step G W T k w x u v (HL:derives G (model W T (Succ W)))
  (HK:derives G (fact T (Succ W) Substitute [k;w;x;v])) :
  branch subst_sort G W T (Succ W) (invoke Substitute [k;w;x;u]) (Eq u v).
Proof.
  unfold branch.
  pose proof (push 4 W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 4 W G _ HK) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  match goal with |-derives ?C _ =>
    pose proof (argument C subst_sort T (Succ W) Substitute
      [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [k;w;x;u] 0 eq_refl (here _ _)) as Hcut;
    pose proof (argument C subst_sort T (Succ W) Substitute
      [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [k;w;x;u] 1 eq_refl (here _ _)) as Hreplacement;
    pose proof (argument C subst_sort T (Succ W) Substitute
      [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [k;w;x;u] 2 eq_refl (here _ _)) as Hinput;
    pose proof (argument C subst_sort T (Succ W) Substitute
      [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [k;w;x;u] 3 eq_refl (here _ _)) as Houtput;
    assert (Hother:derives C (fact (up 4 T) (Succ (up 4 W)) Substitute [Var 0;Var 1;unary TSort (Var 2);up 4 v]))
      by (eapply four_equal;[apply symmetry;exact Hcut|apply symmetry;exact Hreplacement|
        apply symmetry;exact Hinput|apply eq_reflexivity|apply under;exact Hfact]);
    assert (HE:derives C (Eq (up 4 v) (unary TSort (Var 2))))
      by (eapply substitution_sort_value;[apply under;exact Hmodel|exact Hother])
  end.
  eapply transitivity;[apply symmetry;exact Houtput|apply symmetry;exact HE].
Defined.
Definition variable_step c out G W T k w x u v
  (EH:head c=invoke Substitute [Var 0;Var 1;unary TVar (Var 2);out])
  (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Substitute [k;w;x;u]))
  (HK:derives G (fact T (Succ W) Substitute [k;w;x;v])) :
  branch c G W T (Succ W) (invoke Substitute [k;w;x;u]) (Eq u v).
Proof.
  unfold branch.
  pose proof (push (local_count c) W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push (local_count c) W G _ HF) as Hfirst;unfold raise in Hfirst;rewrite fact_rename in Hfirst;cbn [map] in Hfirst.
  pose proof (push (local_count c) W G _ HK) as Hsecond;unfold raise in Hsecond;rewrite fact_rename in Hsecond;cbn [map] in Hsecond.
  match goal with |-derives ?C _ =>
    pose proof (argument C c T (Succ W) Substitute [Var 0;Var 1;unary TVar (Var 2);out] [k;w;x;u] 0 EH (here _ _)) as Hcut;
    pose proof (argument C c T (Succ W) Substitute [Var 0;Var 1;unary TVar (Var 2);out] [k;w;x;u] 1 EH (here _ _)) as Hreplacement;
    pose proof (argument C c T (Succ W) Substitute [Var 0;Var 1;unary TVar (Var 2);out] [k;w;x;u] 2 EH (here _ _)) as Hinput;
    assert (Hf1:derives C (fact (up (local_count c) T) (Succ (up (local_count c) W)) Substitute
      [Var 0;Var 1;unary TVar (Var 2);up (local_count c) u]))
      by (eapply four_equal;[apply symmetry;exact Hcut|apply symmetry;exact Hreplacement|
        apply symmetry;exact Hinput|apply eq_reflexivity|apply under;exact Hfirst]);
    assert (Hf2:derives C (fact (up (local_count c) T) (Succ (up (local_count c) W)) Substitute
      [Var 0;Var 1;unary TVar (Var 2);up (local_count c) v]))
      by (eapply four_equal;[apply symmetry;exact Hcut|apply symmetry;exact Hreplacement|
        apply symmetry;exact Hinput|apply eq_reflexivity|apply under;exact Hsecond])
  end.
  eapply variable_unique;[apply under;exact Hmodel|exact Hf1|exact Hf2].
Defined.
End ArithmeticSubstitutionLeafSteps.
Print Assumptions ArithmeticSubstitutionLeafSteps.sort_step.
Print Assumptions ArithmeticSubstitutionLeafSteps.variable_step.
