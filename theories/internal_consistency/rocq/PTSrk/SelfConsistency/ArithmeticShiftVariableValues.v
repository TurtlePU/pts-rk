(** Exact variable Shift values from numeric insertion and original numeral
    uniqueness. No output constructor or code is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallCongruence ArithmeticNaturalInjectivity ArithmeticIndexBump ArithmeticIndexBumpValues
  ArithmeticShiftIndexViewSyntax ArithmeticShiftIndexView.
Module ArithmeticShiftVariableValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning.ArithmeticArgumentPruning
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticNaturalInjectivity.ArithmeticNaturalInjectivity ArithmeticIndexBump.ArithmeticIndexBump
  ArithmeticShiftIndexViewSyntax.ArithmeticShiftIndexViewSyntax.
Definition point_value G W T k i u a j b z (HM:derives G (model W T (Succ W)))
  (HP:derives G (point T (Succ W) k i u a j))
  (HN:derives G (fact T (Succ W) Natural [b;z])) (HB:derives G (bump k i z)) : derives G (Eq u (unary TVar b)).
Proof.
  pose proof (ArithmeticIndexBumpValues.unique G k i j z (and_right _ _ _ (and_right _ _ _ HP)) HB) as HE.
  eapply ArithmeticEquality.transitivity;[eapply and_left;exact HP|].
  unfold unary;apply pair_equal;[apply eq_reflexivity|].
  eapply natural_injective;[exact HM| |exact HN].
  eapply two_equal;[apply eq_reflexivity|exact HE|eapply and_left;eapply and_right;exact HP].
Defined.
Definition variable_value G W T k a i u b z (HM:derives G (model W T (Succ W)))
  (HA:derives G (fact T (Succ W) Natural [a;i])) (HB:derives G (fact T (Succ W) Natural [b;z]))
  (HI:derives G (bump k i z)) (HF:derives G (fact T (Succ W) Shift [k;unary TVar a;u])) :
  derives G (Eq u (unary TVar b)).
Proof.
  pose proof (push 2 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 2 W G _ HB) as Hnum;unfold raise in Hnum;rewrite fact_rename in Hnum;cbn [map] in Hnum.
  pose proof (push 2 W G _ HI) as Hindex;unfold raise in Hindex;rewrite bump_rename in Hindex.
  pose proof (ArithmeticShiftIndexView.variable_view G W T k a i u HM HA HF) as Hview.
  unfold result in Hview;eapply eliminate;[|exact Hview].
  unfold raise;cbn [rename_formula];rewrite unary_rename.
  eapply point_value;[apply under;exact Hmodel|apply here|apply under;exact Hnum|apply under;exact Hindex].
Defined.
Definition below_value G W T k a i u (HM:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;i])) (HB:derives G (Le (Succ i) k))
  (HF:derives G (fact T (Succ W) Shift [k;unary TVar a;u])) : derives G (Eq u (unary TVar a)).
Proof.
  eapply variable_value;[exact HM|exact HN|exact HN| |exact HF].
  apply or_left,and_intro;[exact HB|apply eq_reflexivity].
Defined.
Definition above_value G W T k a i u b (HM:derives G (model W T (Succ W)))
  (HA:derives G (fact T (Succ W) Natural [a;i])) (HB:derives G (fact T (Succ W) Natural [b;Succ i]))
  (HI:derives G (Le k i)) (HF:derives G (fact T (Succ W) Shift [k;unary TVar a;u])) :
  derives G (Eq u (unary TVar b)).
Proof.
  eapply variable_value;[exact HM|exact HA|exact HB| |exact HF].
  apply or_right,and_intro;[exact HI|apply eq_reflexivity].
Defined.
End ArithmeticShiftVariableValues.
Print Assumptions ArithmeticShiftVariableValues.variable_value.
Print Assumptions ArithmeticShiftVariableValues.below_value.
Print Assumptions ArithmeticShiftVariableValues.above_value.
