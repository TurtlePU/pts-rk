(** Reverse completion of an original variable insertion square.
    The existing three edges supply all numerical and code witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticFactTransport ArithmeticShiftIndexViewSyntax ArithmeticShiftIndexView
  ArithmeticShiftIndexChainSyntax ArithmeticShiftIndexChain ArithmeticIndexReverseCompletion ArithmeticShiftConstructors.
Module ArithmeticShiftVariableReverse.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticShiftIndexChainSyntax.ArithmeticShiftIndexChainSyntax.
Definition values_complete G W T j k i b u a x z c y (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HL:derives G (point T (Succ W) k (Succ j) i u a x z))
  (HR:derives G (ArithmeticShiftIndexViewSyntax.point T (Succ W) j i b c y))
  (HB:derives G (Le (invoke Shift [k;b;u]) W)) : derives G (fact T (Succ W) Shift [k;b;u]).
Proof.
  eapply (transport _ _ _ _ [k;unary TVar c;unary TVar x]).
  - split;[apply eq_reflexivity|split;[apply symmetry;exact (and_left _ _ _ HR)|
      split;[apply symmetry;exact (and_left _ _ _ HL)|exact tt]]].
  - eapply ArithmeticShiftConstructors.variable;[exact HM|exact (and_left _ _ _ (and_right _ _ _ HR))|
      exact (and_left _ _ _ (and_right _ _ _ HL))| |].
    + eapply ArithmeticIndexReverseCompletion.complete;[exact HK|
        exact (and_right _ _ _ (and_right _ _ _ HR))|
        exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HL)))|
        exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HL)))].
    + eapply (left_equality _ (invoke Shift [k;b;u]));[apply call_equal|exact HB].
      split;[apply eq_reflexivity|split;[exact (and_left _ _ _ HR)|split;[exact (and_left _ _ _ HL)|exact tt]]].
Defined.
Definition complete_right G W T j k i b u a x z (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HL:derives G (point T (Succ W) k (Succ j) i u a x z))
  (HR:derives G (ArithmeticShiftIndexViewSyntax.result W T j i b))
  (HB:derives G (Le (invoke Shift [k;b;u]) W)) : derives G (fact T (Succ W) Shift [k;b;u]).
Proof.
  pose proof (push 2 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 2 W G _ HK) as Hcut.
  pose proof (push 2 W G _ HL) as Hleft;unfold raise in Hleft;rewrite point_rename in Hleft.
  pose proof (push 2 W G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound.
  unfold ArithmeticShiftIndexViewSyntax.result in HR;eapply eliminate;[|exact HR].
  unfold raise;rewrite fact_rename;cbn [map rename_term].
  eapply values_complete;[apply under;exact Hmodel|apply under;exact Hcut|apply under;exact Hleft|apply here|apply under;exact Hbound].
Defined.
Definition complete_results G W T j k i b u (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HL:derives G (result W T k (Succ j) i u))
  (HR:derives G (ArithmeticShiftIndexViewSyntax.result W T j i b))
  (HB:derives G (Le (invoke Shift [k;b;u]) W)) : derives G (fact T (Succ W) Shift [k;b;u]).
Proof.
  pose proof (push 3 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 W G _ HK) as Hcut.
  pose proof (push 3 W G _ HR) as Hright;unfold raise in Hright;rewrite ArithmeticShiftIndexViewSyntax.result_rename in Hright.
  pose proof (push 3 W G _ HB) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite invoke_rename in Hbound.
  unfold result in HL;eapply eliminate;[|exact HL].
  unfold raise;rewrite fact_rename;cbn [map rename_term].
  eapply complete_right;[apply under;exact Hmodel|apply under;exact Hcut|apply here|apply under;exact Hright|apply under;exact Hbound].
Defined.
Definition variable_complete G W T j k a i x b u (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HN:derives G (fact T (Succ W) Natural [a;i]))
  (H1:derives G (fact T (Succ W) Shift [j;unary TVar a;x])) (H2:derives G (fact T (Succ W) Shift [Succ j;b;u]))
  (H3:derives G (fact T (Succ W) Shift [k;unary TVar a;b]))
  (HB:derives G (Le (invoke Shift [k;x;u]) W)) : derives G (fact T (Succ W) Shift [k;x;u]).
Proof.
  eapply complete_results;[exact HM|exact HK| | |exact HB].
  - eapply ArithmeticShiftIndexChain.two_shifts;[exact HM|exact HN|exact H3|exact H2].
  - eapply ArithmeticShiftIndexView.variable_view;[exact HM|exact HN|exact H1].
Defined.
End ArithmeticShiftVariableReverse.
Print Assumptions ArithmeticShiftVariableReverse.variable_complete.
