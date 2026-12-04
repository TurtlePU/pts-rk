(** Construct the decremented variable after insertion. Adjacent numerical
    indices and both actual new codes are recovered from the Shift facts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticIndexBumpValues ArithmeticSubstitutionVariableValues
  ArithmeticShiftIndexViewSyntax ArithmeticShiftIndexView ArithmeticSubstitutionConstructors ArithmeticSubstitutionTransportLeaves.
Module ArithmeticSubstitutionTransportAbove.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticShiftIndexViewSyntax.ArithmeticShiftIndexViewSyntax ArithmeticSubstitutionTransportLeaves.ArithmeticSubstitutionTransportLeaves.
Definition values_complete G W T j k v i x h c z d w (HM:derives G (model W T (Succ W)))
  (HJ:derives G (Le j i)) (HL:derives G (point T (Succ W) k i x c z))
  (HR:derives G (point T (Succ W) (Succ k) (Succ i) h d w)) (HC:derives G (fact T (Succ W) Code [v]))
  (HB:derives G (Le (invoke Substitute [j;v;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  pose proof (ArithmeticIndexBumpValues.successor_square G k i z w
    (and_right _ _ _ (and_right _ _ _ HL)) (and_right _ _ _ (and_right _ _ _ HR))) as E.
  eapply values_transport;[exact (and_left _ _ _ HR)|exact (and_left _ _ _ HL)|].
  eapply ArithmeticSubstitutionConstructors.above;[exact HM|exact HC| |eapply and_left;eapply and_right;exact HL| |].
  - eapply two_equal;[apply eq_reflexivity|exact E|eapply and_left;eapply and_right;exact HR].
  - eapply transitive;[exact HJ|eapply ArithmeticIndexBumpValues.growth;eapply and_right;eapply and_right;exact HL].
  - exact (values_bound G W j v h x _ _ (and_left _ _ _ HR) (and_left _ _ _ HL) HB).
Defined.
Definition with_left G W T j k v i x h c z (HM:derives G (model W T (Succ W)))
  (HJ:derives G (Le j i)) (HL:derives G (point T (Succ W) k i x c z))
  (HR:derives G (result W T (Succ k) (Succ i) h)) (HC:derives G (fact T (Succ W) Code [v]))
  (HB:derives G (Le (invoke Substitute [j;v;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 W G _ HJ) as PJ.
  pose proof (push 2 W G _ HL) as PL;unfold raise in PL;rewrite point_rename in PL.
  pose proof (push 2 W G _ HC) as PC;unfold raise in PC;rewrite fact_rename in PC;cbn [map] in PC.
  pose proof (push 2 W G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map] in PB.
  unfold result in HR;eapply eliminate;[|exact HR].
  unfold raise;rewrite fact_rename;cbn [map].
  eapply values_complete;[apply under;exact PM|apply under;exact PJ|apply under;exact PL|apply here|
    apply under;exact PC|apply under;exact PB].
Defined.
Definition from_views G W T j k v i x h (HM:derives G (model W T (Succ W)))
  (HJ:derives G (Le j i)) (HL:derives G (result W T k i x))
  (HR:derives G (result W T (Succ k) (Succ i) h)) (HC:derives G (fact T (Succ W) Code [v]))
  (HB:derives G (Le (invoke Substitute [j;v;h;x]) W)) : derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  pose proof (push 2 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
  pose proof (push 2 W G _ HJ) as PJ.
  pose proof (push 2 W G _ HR) as PR;unfold raise in PR;rewrite result_rename in PR;cbn [rename_term] in PR.
  pose proof (push 2 W G _ HC) as PC;unfold raise in PC;rewrite fact_rename in PC;cbn [map] in PC.
  pose proof (push 2 W G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map] in PB.
  unfold result in HL;eapply eliminate;[|exact HL].
  unfold raise;rewrite fact_rename;cbn [map].
  eapply with_left;[apply under;exact PM|apply under;exact PJ|apply here|apply under;exact PR|
    apply under;exact PC|apply under;exact PB].
Defined.
Definition above G W T j k u v a i b s x h (HM:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;Succ i])) (HB:derives G (fact T (Succ W) Natural [b;i]))
  (HJ:derives G (Le j i)) (HS:derives G (fact T (Succ W) Substitute [j;u;unary TVar a;s]))
  (HX:derives G (fact T (Succ W) Shift [k;s;x])) (HH:derives G (fact T (Succ W) Shift [Succ k;unary TVar a;h]))
  (HC:derives G (fact T (Succ W) Code [v])) (HW:derives G (Le (invoke Substitute [j;v;h;x]) W)) :
  derives G (fact T (Succ W) Substitute [j;v;h;x]).
Proof.
  pose proof (ArithmeticSubstitutionVariableValues.above_value G W T j u a i b s HM HN HB HJ HS) as ES.
  eapply from_views;[exact HM|exact HJ| | |exact HC|exact HW].
  - eapply ArithmeticShiftIndexView.variable_view;[exact HM|exact HB|].
    eapply transport;[|exact HX].
    split;[apply eq_reflexivity|split;[exact ES|split;[apply eq_reflexivity|exact tt]]].
  - eapply ArithmeticShiftIndexView.variable_view;[exact HM|exact HN|exact HH].
Defined.
End ArithmeticSubstitutionTransportAbove.
Print Assumptions ArithmeticSubstitutionTransportAbove.above.
