(** The decrementing variable case of annotated interchange. Successor
    insertion preserves the adjacent input indices; every code is extracted. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticIndexBumpValues
  ArithmeticSubstitutionVariableValues ArithmeticShiftIndexViewSyntax ArithmeticShiftIndexView.
Module ArithmeticInterchangeHighVariables.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticShiftIndexViewSyntax.ArithmeticShiftIndexViewSyntax.
Definition values_equal G W T j k v i x h y c z d w (HM:derives G (model W T (Succ W)))
  (HJ:derives G (Le j i)) (HL:derives G (point T (Succ W) k i x c z))
  (HR:derives G (point T (Succ W) (Succ k) (Succ i) h d w))
  (HY:derives G (fact T (Succ W) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose proof (ArithmeticIndexBumpValues.successor_square G k i z w
    (and_right _ _ _ (and_right _ _ _ HL)) (and_right _ _ _ (and_right _ _ _ HR))) as E.
  eapply ArithmeticEquality.transitivity;[eapply and_left;exact HL|apply symmetry].
  eapply ArithmeticSubstitutionVariableValues.above_value.
  - exact HM.
  - eapply two_equal;[apply eq_reflexivity|exact E|eapply and_left;eapply and_right;exact HR].
  - eapply and_left;eapply and_right;exact HL.
  - eapply transitive;[exact HJ|eapply ArithmeticIndexBumpValues.growth;eapply and_right;eapply and_right;exact HL].
  - eapply transport;[|exact HY].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;exact HR|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition compare_right G W T j k v i x h y c z (HM:derives G (model W T (Succ W)))
  (HJ:derives G (Le j i)) (HL:derives G (point T (Succ W) k i x c z))
  (HR:derives G (result W T (Succ k) (Succ i) h))
  (HY:derives G (fact T (Succ W) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose proof (push 2 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 2 W G _ HJ) as Hcut.
  pose proof (push 2 W G _ HL) as Hleft;unfold raise in Hleft;rewrite point_rename in Hleft.
  pose proof (push 2 W G _ HY) as Hsubst;unfold raise in Hsubst;rewrite fact_rename in Hsubst;cbn [map] in Hsubst.
  unfold result in HR;eapply eliminate;[|exact HR].
  eapply values_equal;[apply under;exact Hmodel|apply under;exact Hcut|apply under;exact Hleft|apply here|apply under;exact Hsubst].
Defined.
Definition compare_results G W T j k v i x h y (HM:derives G (model W T (Succ W)))
  (HJ:derives G (Le j i)) (HL:derives G (result W T k i x))
  (HR:derives G (result W T (Succ k) (Succ i) h))
  (HY:derives G (fact T (Succ W) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose proof (push 2 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 2 W G _ HJ) as Hcut.
  pose proof (push 2 W G _ HR) as Hright;unfold raise in Hright;rewrite result_rename in Hright;cbn [rename_term] in Hright.
  pose proof (push 2 W G _ HY) as Hsubst;unfold raise in Hsubst;rewrite fact_rename in Hsubst;cbn [map] in Hsubst.
  unfold result in HL;eapply eliminate;[|exact HL].
  eapply compare_right;[apply under;exact Hmodel|apply under;exact Hcut|apply here|apply under;exact Hright|apply under;exact Hsubst].
Defined.
Definition above G W T j k u v a i b s x h y (HM:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;Succ i])) (HB:derives G (fact T (Succ W) Natural [b;i]))
  (HJ:derives G (Le j i)) (HS:derives G (fact T (Succ W) Substitute [j;u;unary TVar a;s]))
  (HX:derives G (fact T (Succ W) Shift [k;s;x]))
  (HH:derives G (fact T (Succ W) Shift [Succ k;unary TVar a;h]))
  (HY:derives G (fact T (Succ W) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose proof (ArithmeticSubstitutionVariableValues.above_value G W T j u a i b s HM HN HB HJ HS) as ES.
  eapply compare_results;[exact HM|exact HJ| | |exact HY].
  - eapply ArithmeticShiftIndexView.variable_view;[exact HM|exact HB|].
    eapply transport;[|exact HX].
    split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]].
  - eapply ArithmeticShiftIndexView.variable_view;[exact HM|exact HN|exact HH].
Defined.
End ArithmeticInterchangeHighVariables.
Print Assumptions ArithmeticInterchangeHighVariables.above.
