(** Variable-substitution functionality with all numeral witnesses recovered
    from the ORIGINAL accepted clause. No decoded index premise is supplied. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCallArguments ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts
  ArithmeticConstructorInversion ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableValues.
Module ArithmeticSubstitutionVariableFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallArguments.ArithmeticCallArguments
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticConstructorInversion.ArithmeticConstructorInversion
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableValues.ArithmeticSubstitutionVariableValues.
Definition variable_case G q W T k v a u z (HL:derives G (model W T (Succ W)))
  (HK:derives G (fact T (Succ W) Substitute [k;v;unary TVar a;z])) :
  branch (clause q) G W T (Succ W) (invoke Substitute [k;v;unary TVar a;u]) (Eq u z).
Proof.
  unfold branch.
  pose proof (push (local_count (clause q)) W G _ HL) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push (local_count (clause q)) W G _ HK) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  match goal with |-derives ?C _ =>
    pose proof (argument C (clause q) T (Succ W) Substitute [Var 0;Var 1;unary TVar (Var 2);output q]
      [k;v;unary TVar a;u] 0 (head_exact q) (here _ _)) as Hcut;
    pose proof (argument C (clause q) T (Succ W) Substitute [Var 0;Var 1;unary TVar (Var 2);output q]
      [k;v;unary TVar a;u] 1 (head_exact q) (here _ _)) as Hreplacement;
    pose proof (argument C (clause q) T (Succ W) Substitute [Var 0;Var 1;unary TVar (Var 2);output q]
      [k;v;unary TVar a;u] 2 (head_exact q) (here _ _)) as Hinput;
    pose proof (output_equation C q T (Succ W) k v a u (here _ _)) as Houtput;
    pose proof (input_fact C q T (Succ W) (invoke Substitute [k;v;unary TVar a;u]) (here _ _)) as Hnum;
    assert (Hother:derives C (fact (up (local_count (clause q)) T) (Succ (up (local_count (clause q)) W))
      Substitute [Var 0;Var 1;unary TVar (Var 2);up (local_count (clause q)) z]))
      by (eapply four_equal;[apply symmetry;exact Hcut|apply symmetry;exact Hreplacement|
        apply symmetry;exact Hinput|apply eq_reflexivity|apply under;exact Hfact]);
    assert (HE:derives C (Eq (up (local_count (clause q)) z) (output q)))
  end.
  { destruct q.
    - eapply below_value;[apply under;exact Hmodel|exact Hnum| |exact Hother].
      match goal with |-derives ?C _=>exact (and_left _ _ _ (tests C subst_below T (Succ W)
        (invoke Substitute [k;v;unary TVar a;u]) (here _ _))) end.
    - eapply selected_value;[apply under;exact Hmodel|exact Hnum|exact Hother].
    - eapply above_value;[apply under;exact Hmodel|exact Hnum| | |exact Hother].
      + match goal with |-derives ?C _=>exact (premise C subst_above T (Succ W)
          (invoke Substitute [k;v;unary TVar a;u]) 2 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) end.
      + match goal with |-derives ?C _=>exact (and_left _ _ _ (tests C subst_above T (Succ W)
          (invoke Substitute [k;v;unary TVar a;u]) (here _ _))) end.
  }
  eapply transitivity;[apply symmetry;exact Houtput|apply symmetry;exact HE].
Defined.
Definition variable_unique G W T k v a u z (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Substitute [k;v;unary TVar a;u]))
  (HK:derives G (fact T (Succ W) Substitute [k;v;unary TVar a;z])) : derives G (Eq u z).
Proof.
  eapply run;[|exact (substitution_invert G TVar W T (Succ W) k v a u HL HF)].
  change (branches [subst_below;subst_selected;subst_above] G W T (Succ W)
    (invoke Substitute [k;v;unary TVar a;u]) (Eq u z)).
  split;[exact (variable_case G Below W T k v a u z HL HK)|].
  split;[exact (variable_case G Selected W T k v a u z HL HK)|].
  split;[exact (variable_case G Above W T k v a u z HL HK)|exact tt].
Defined.
End ArithmeticSubstitutionVariableFunctionality.
Print Assumptions ArithmeticSubstitutionVariableFunctionality.variable_unique.
