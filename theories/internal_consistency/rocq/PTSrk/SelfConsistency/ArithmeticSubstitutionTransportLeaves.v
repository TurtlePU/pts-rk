(** Construct transported substitution in sort, copied-variable and selected
    variable cases. The exact original Code guard and new head bound remain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticFactTransport
  ArithmeticOperationLeaves ArithmeticShiftFunctionality ArithmeticShiftVariableValues ArithmeticSubstitutionVariableValues ArithmeticSubstitutionConstructors.
Module ArithmeticSubstitutionTransportLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport.
Definition values_bound G W j v h x a b (HH:derives G (Eq h a)) (HX:derives G (Eq x b))
  (HB:derives G (Le (invoke Substitute [j;v;h;x]) W)) : derives G (Le (invoke Substitute [j;v;a;b]) W).
Proof. eapply left_equality;[apply call_equal|exact HB].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HH|split;[exact HX|exact tt]]]]. Defined.
Definition values_transport G W T j v h x a b (HH:derives G (Eq h a)) (HX:derives G (Eq x b))
  (HF:derives G (fact T (Succ W) Substitute [j;v;a;b])) : derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof. eapply transport;[|exact HF].
  split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HH|split;[apply symmetry;exact HX|exact tt]]]]. Defined.
Definition sort G W T j k u v a i s x h (HM:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;i])) (HC:derives G (fact T (Succ W) Code [v]))
  (HS:derives G (fact T (Succ W) Substitute [j;u;unary TSort a;s]))
  (HX:derives G (fact T (Succ W) Shift [k;s;x]))
  (HH:derives G (fact T (Succ W) Shift [Succ k;unary TSort a;h]))
  (HB:derives G (Le (invoke Substitute [j;v;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  pose proof (ArithmeticOperationLeaves.substitution_sort_value G W T (Succ W) j u a s HM HS) as ES.
  pose proof (ArithmeticOperationLeaves.shift_sort_value G W T (Succ W) (Succ k) a h HM HH) as EH.
  assert (EX:derives G (Eq x (unary TSort a))).
  { eapply ArithmeticOperationLeaves.shift_sort_value;[exact HM|].
    eapply transport;[|exact HX].
    split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]]. }
  eapply values_transport;[exact EH|exact EX|].
  eapply (ArithmeticSubstitutionConstructors.copy _ false);[exact HM|exact HC|exact HN|apply eq_reflexivity|].
  exact (values_bound G W j v h x _ _ EH EX HB).
Defined.
Definition below G W T j k u v a i s x h (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le j k)) (HN:derives G (fact T (Succ W) Natural [a;i])) (HI:derives G (Le (Succ i) j))
  (HC:derives G (fact T (Succ W) Code [v]))
  (HS:derives G (fact T (Succ W) Substitute [j;u;unary TVar a;s]))
  (HX:derives G (fact T (Succ W) Shift [k;s;x]))
  (HH:derives G (fact T (Succ W) Shift [Succ k;unary TVar a;h]))
  (HB:derives G (Le (invoke Substitute [j;v;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  pose proof (ArithmeticSubstitutionVariableValues.below_value G W T j u a i s HM HN HI HS) as ES.
  pose proof (ArithmeticShiftVariableValues.below_value G W T (Succ k) a i h HM HN
    (successor_right _ _ _ (transitive _ _ _ _ HI HK)) HH) as EH.
  assert (EX:derives G (Eq x (unary TVar a))).
  { eapply ArithmeticShiftVariableValues.below_value;[exact HM|exact HN|eapply transitive;[exact HI|exact HK]|].
    eapply transport;[|exact HX].
    split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]]. }
  eapply values_transport;[exact EH|exact EX|].
  eapply (ArithmeticSubstitutionConstructors.copy _ true);[exact HM|exact HC|exact HN|exact HI|].
  exact (values_bound G W j v h x _ _ EH EX HB).
Defined.
Definition selected G W T j k u v a s x h (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le j k)) (HN:derives G (fact T (Succ W) Natural [a;j])) (HC:derives G (fact T (Succ W) Code [v]))
  (HS:derives G (fact T (Succ W) Substitute [j;u;unary TVar a;s]))
  (HX:derives G (fact T (Succ W) Shift [k;s;x])) (HV:derives G (fact T (Succ W) Shift [k;u;v]))
  (HH:derives G (fact T (Succ W) Shift [Succ k;unary TVar a;h]))
  (HB:derives G (Le (invoke Substitute [j;v;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  pose proof (ArithmeticSubstitutionVariableValues.selected_value G W T j u a s HM HN HS) as ES.
  pose proof (ArithmeticShiftVariableValues.below_value G W T (Succ k) a j h HM HN (successor_monotone _ _ _ HK) HH) as EH.
  assert (EX:derives G (Eq x v)).
  { eapply ArithmeticShiftFunctionality.shift_unique;[exact HM| |exact HV].
    eapply transport;[|exact HX].
    split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]]. }
  eapply values_transport;[exact EH|exact EX|].
  apply ArithmeticSubstitutionConstructors.selected;[exact HM|exact HC|exact HN|].
  exact (values_bound G W j v h x _ _ EH EX HB).
Defined.
End ArithmeticSubstitutionTransportLeaves.
Print Assumptions ArithmeticSubstitutionTransportLeaves.sort.
Print Assumptions ArithmeticSubstitutionTransportLeaves.below.
Print Assumptions ArithmeticSubstitutionTransportLeaves.selected.
