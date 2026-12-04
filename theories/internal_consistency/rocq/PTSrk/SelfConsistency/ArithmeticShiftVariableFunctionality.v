(** Functionality of variable shift with no externally supplied numeral value.
    Both numeric witnesses and cutoff guards come from the ORIGINAL clause. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCallArguments ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerFacts
  ArithmeticConstructorInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticShiftVariable.
Module ArithmeticShiftVariableFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallArguments.ArithmeticCallArguments
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticConstructorInversion.ArithmeticConstructorInversion
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticShiftVariable.ArithmeticShiftVariable.
Definition below_case G W T k a u v (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Shift [k;unary TVar a;v])) :
  branch shift_below G W T (Succ W) (invoke Shift [k;unary TVar a;u]) (Eq u v).
Proof.
  unfold branch.
  pose proof (push 3 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push 3 W G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  match goal with |-derives ?C _ =>
    pose proof (argument C shift_below T (Succ W) Shift
      [Var 0;unary TVar (Var 1);unary TVar (Var 1)] [k;unary TVar a;u] 0 eq_refl (here _ _)) as HK;
    pose proof (argument C shift_below T (Succ W) Shift
      [Var 0;unary TVar (Var 1);unary TVar (Var 1)] [k;unary TVar a;u] 1 eq_refl (here _ _)) as HA;
    pose proof (argument C shift_below T (Succ W) Shift
      [Var 0;unary TVar (Var 1);unary TVar (Var 1)] [k;unary TVar a;u] 2 eq_refl (here _ _)) as HO;
    pose proof (premise C shift_below T (Succ W) (invoke Shift [k;unary TVar a;u])
      0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HN;
    pose proof (and_left _ _ _ (tests C shift_below T (Succ W) (invoke Shift [k;unary TVar a;u]) (here _ _))) as HB
  end.
  match goal with |-derives ?C _ =>assert (Hother:derives C (fact (up 3 T) (Succ (up 3 W)) Shift
    [Var 0;unary TVar (Var 1);up 3 v]))
    by (eapply three_equal;[apply symmetry;exact HK|apply symmetry;exact HA|apply eq_reflexivity|apply under;exact Hfact]) end.
  match goal with |-derives ?C _ =>assert (HE:derives C (Eq (up 3 v) (unary TVar (Var 1))))
    by (eapply shift_below_value;[apply under;exact HM|exact HN|exact HB|exact Hother]) end.
  eapply transitivity;[apply symmetry;exact HO|apply symmetry;exact HE].
Defined.
Definition above_case G W T k a u v (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Shift [k;unary TVar a;v])) :
  branch shift_above G W T (Succ W) (invoke Shift [k;unary TVar a;u]) (Eq u v).
Proof.
  unfold branch.
  pose proof (push 4 W G _ HL) as HM;unfold raise in HM;rewrite model_rename in HM.
  pose proof (push 4 W G _ HF) as Hfact;unfold raise in Hfact;rewrite fact_rename in Hfact;cbn [map] in Hfact.
  match goal with |-derives ?C _ =>
    pose proof (argument C shift_above T (Succ W) Shift
      [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;unary TVar a;u] 0 eq_refl (here _ _)) as HK;
    pose proof (argument C shift_above T (Succ W) Shift
      [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;unary TVar a;u] 1 eq_refl (here _ _)) as HA;
    pose proof (argument C shift_above T (Succ W) Shift
      [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [k;unary TVar a;u] 2 eq_refl (here _ _)) as HO;
    pose proof (premise C shift_above T (Succ W) (invoke Shift [k;unary TVar a;u])
      0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HN;
    pose proof (premise C shift_above T (Succ W) (invoke Shift [k;unary TVar a;u])
      1 Natural [Var 3;Succ (Var 2)] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
    pose proof (and_left _ _ _ (tests C shift_above T (Succ W) (invoke Shift [k;unary TVar a;u]) (here _ _))) as HB
  end.
  match goal with |-derives ?C _ =>assert (Hother:derives C (fact (up 4 T) (Succ (up 4 W)) Shift
    [Var 0;unary TVar (Var 1);up 4 v]))
    by (eapply three_equal;[apply symmetry;exact HK|apply symmetry;exact HA|apply eq_reflexivity|apply under;exact Hfact]) end.
  match goal with |-derives ?C _ =>assert (HE:derives C (Eq (up 4 v) (unary TVar (Var 3))))
    by (eapply shift_above_value;[apply under;exact HM|exact HN|exact HS|exact HB|exact Hother]) end.
  eapply transitivity;[apply symmetry;exact HO|apply symmetry;exact HE].
Defined.
Definition variable_unique G W T k a u v (HL:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Shift [k;unary TVar a;u]))
  (HK:derives G (fact T (Succ W) Shift [k;unary TVar a;v])) : derives G (Eq u v).
Proof.
  eapply run;[|exact (shift_invert G TVar W T (Succ W) k a u HL HF)].
  change (branches [shift_below;shift_above] G W T (Succ W) (invoke Shift [k;unary TVar a;u]) (Eq u v)).
  split;[exact (below_case G W T k a u v HL HK)|].
  split;[exact (above_case G W T k a u v HL HK)|exact tt].
Defined.
End ArithmeticShiftVariableFunctionality.
Print Assumptions ArithmeticShiftVariableFunctionality.variable_unique.
