(** Compose two literal Shift facts on a variable, extracting all output
    codes and numerical intermediates inside EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticIndexBump
  ArithmeticShiftIndexViewSyntax ArithmeticShiftIndexView ArithmeticShiftIndexChainSyntax.
Module ArithmeticShiftIndexChain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticIndexBump.ArithmeticIndexBump
  ArithmeticShiftIndexChainSyntax.ArithmeticShiftIndexChainSyntax.
Definition tail G W T j k i b a u (HM:derives G (model W T (Succ W)))
  (HA:derives G (Le a W)) (HN:derives G (fact T (Succ W) Natural [b;a]))
  (H1:derives G (bump j i a)) (H2:derives G (fact T (Succ W) Shift [k;unary TVar b;u])) :
  derives G (result W T j k i u).
Proof.
  pose proof (push 2 W G _ HA) as Hbound.
  pose proof (push 2 W G _ H1) as Hfirst;unfold raise in Hfirst;rewrite bump_rename in Hfirst.
  pose proof (ArithmeticShiftIndexView.variable_view G W T k b a u HM HN H2) as Hview.
  unfold ArithmeticShiftIndexViewSyntax.result in Hview;eapply eliminate;[|exact Hview].
  unfold raise;rewrite result_rename.
  eapply introduce;[apply under;exact Hbound|eapply and_left;apply here|
    eapply and_left;eapply and_right;apply here|apply under;exact Hfirst|eapply and_right;eapply and_right;apply here].
Defined.
Definition two_shifts G W T j k a i b u (HM:derives G (model W T (Succ W)))
  (HN:derives G (fact T (Succ W) Natural [a;i]))
  (H1:derives G (fact T (Succ W) Shift [j;unary TVar a;b]))
  (H2:derives G (fact T (Succ W) Shift [k;b;u])) : derives G (result W T j k i u).
Proof.
  pose proof (push 2 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 2 W G _ H2) as Hsecond;unfold raise in Hsecond;rewrite fact_rename in Hsecond;cbn [map] in Hsecond.
  pose proof (ArithmeticShiftIndexView.variable_view G W T j a i b HM HN H1) as Hview.
  unfold ArithmeticShiftIndexViewSyntax.result in Hview;eapply eliminate;[|exact Hview].
  unfold raise;rewrite result_rename.
  match goal with |-derives ?C _=>assert (Hnum:derives C (fact (up 2 T) (Succ (up 2 W)) Natural [Var 1;Var 0]))
    by (eapply and_left;eapply and_right;apply here) end.
  eapply tail;[apply under;exact Hmodel| |exact Hnum|eapply and_right;eapply and_right;apply here|].
  - apply reflects;exact (field_bound _ (up 2 T) (Succ (up 2 W)) Natural [Var 1;Var 0] 1 Hnum).
  - eapply transport;[|apply under;exact Hsecond].
    split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticShiftIndexChain.
Print Assumptions ArithmeticShiftIndexChain.two_shifts.
