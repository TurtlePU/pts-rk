(** Compose two original Shift facts while retaining all four child facts.
    Every intermediate code is recovered by bounded clause inversion. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticShiftNodeView ArithmeticShiftNodeChainSyntax.
Module ArithmeticShiftNodeChain.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticShiftNodeChainSyntax.ArithmeticShiftNodeChainSyntax.
Definition tail G q W T j k a b x y u (HM:derives G (model W T (Succ W)))
  (HA:derives G (fact T (Succ W) Shift [j;a;x])) (HB:derives G (fact T (Succ W) Shift [next q j;b;y]))
  (HK:derives G (fact T (Succ W) Shift [k;binary (tag q) x y;u])) : derives G (result q W T j k a b u).
Proof.
  pose proof (push 2 W G _ HA) as Hfirst;unfold raise in Hfirst;rewrite fact_rename in Hfirst;cbn [map] in Hfirst.
  pose proof (push 2 W G _ HB) as Hsecond;unfold raise in Hsecond;rewrite fact_rename in Hsecond;cbn [map] in Hsecond;rewrite next_rename in Hsecond.
  pose proof (ArithmeticShiftNodeView.node_view G q W T k x y u HM HK) as HV.
  unfold ArithmeticShiftNodeView.result in HV;eapply eliminate;[|exact HV].
  unfold raise;rewrite result_rename.
  eapply introduce;[eapply and_left;apply here|apply under;exact Hfirst|apply under;exact Hsecond|
    eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition two_shifts G q W T j k a b v u (HM:derives G (model W T (Succ W)))
  (H1:derives G (fact T (Succ W) Shift [j;binary (tag q) a b;v]))
  (H2:derives G (fact T (Succ W) Shift [k;v;u])) : derives G (result q W T j k a b u).
Proof.
  pose proof (push 2 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 2 W G _ H2) as Hsecond;unfold raise in Hsecond;rewrite fact_rename in Hsecond;cbn [map] in Hsecond.
  pose proof (ArithmeticShiftNodeView.node_view G q W T j a b v HM H1) as HV.
  unfold ArithmeticShiftNodeView.result in HV;eapply eliminate;[|exact HV].
  unfold raise;rewrite result_rename.
  eapply tail;[apply under;exact Hmodel|eapply and_left;eapply and_right;apply here|
    eapply and_right;eapply and_right;apply here|].
  eapply transport;[|apply under;exact Hsecond].
  split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticShiftNodeChain.
Print Assumptions ArithmeticShiftNodeChain.two_shifts.
