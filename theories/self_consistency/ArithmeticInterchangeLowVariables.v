(** The copied and selected variable cases of Shift/Substitute interchange.
    Equalities are consequences of literal original facts in the same model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticFactTransport ArithmeticShiftFunctionality ArithmeticSubstitutionVariableValues ArithmeticShiftVariableValues.
Module ArithmeticInterchangeLowVariables.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport.
Definition below G W T j k u v a i s x h y (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le j k)) (HN:derives G (fact T (Succ W) Natural [a;i])) (HI:derives G (Le (Succ i) j))
  (HS:derives G (fact T (Succ W) Substitute [j;u;unary TVar a;s]))
  (HX:derives G (fact T (Succ W) Shift [k;s;x]))
  (HH:derives G (fact T (Succ W) Shift [Succ k;unary TVar a;h]))
  (HY:derives G (fact T (Succ W) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose proof (ArithmeticSubstitutionVariableValues.below_value G W T j u a i s HM HN HI HS) as ES.
  pose proof (ArithmeticShiftVariableValues.below_value G W T (Succ k) a i h HM HN
    (successor_right _ _ _ (transitive _ _ _ _ HI HK)) HH) as EH.
  eapply ArithmeticEquality.transitivity.
  - eapply ArithmeticShiftVariableValues.below_value;[exact HM|exact HN|eapply transitive;[exact HI|exact HK]|].
    eapply transport;[|exact HX].
    split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]].
  - apply symmetry;eapply ArithmeticSubstitutionVariableValues.below_value;[exact HM|exact HN|exact HI|].
    eapply transport;[|exact HY].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EH|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition selected G W T j k u v a s x h y (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le j k)) (HN:derives G (fact T (Succ W) Natural [a;j]))
  (HS:derives G (fact T (Succ W) Substitute [j;u;unary TVar a;s]))
  (HX:derives G (fact T (Succ W) Shift [k;s;x]))
  (HV:derives G (fact T (Succ W) Shift [k;u;v]))
  (HH:derives G (fact T (Succ W) Shift [Succ k;unary TVar a;h]))
  (HY:derives G (fact T (Succ W) Substitute [j;v;h;y])) : derives G (Eq x y).
Proof.
  pose proof (ArithmeticSubstitutionVariableValues.selected_value G W T j u a s HM HN HS) as ES.
  pose proof (ArithmeticShiftVariableValues.below_value G W T (Succ k) a j h HM HN
    (successor_monotone _ _ _ HK) HH) as EH.
  eapply ArithmeticEquality.transitivity.
  - eapply ArithmeticShiftFunctionality.shift_unique;[exact HM| |exact HV].
    eapply transport;[|exact HX].
    split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]].
  - apply symmetry;eapply ArithmeticSubstitutionVariableValues.selected_value;[exact HM|exact HN|].
    eapply transport;[|exact HY].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EH|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticInterchangeLowVariables.
Print Assumptions ArithmeticInterchangeLowVariables.below.
Print Assumptions ArithmeticInterchangeLowVariables.selected.
