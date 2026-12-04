(** Ordered insertion commutes on original coded variables. All numeric
    and output witnesses are extracted from the four accepted Shift facts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallCongruence ArithmeticFactTransport ArithmeticNaturalInjectivity
  ArithmeticIndexBump ArithmeticShiftIndexChainSyntax ArithmeticShiftIndexChain.
Module ArithmeticShiftVariableSquare.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticShiftIndexChainSyntax.ArithmeticShiftIndexChainSyntax.
Definition values_equal G W T j k i u v a b x c d y (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HL:derives G (point T (Succ W) j k i u a b x))
  (HR:derives G (point T (Succ W) k (Succ j) i v c d y)) : derives G (Eq u v).
Proof.
  assert (HI:derives G (Eq x y)).
  { eapply ArithmeticIndexBump.square;[exact HK|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HL)))|
      exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HL)))|
      exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HR)))|
      exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HR)))]. }
  assert (HE:derives G (Eq b d)).
  { eapply ArithmeticNaturalInjectivity.natural_injective;[exact HM| |exact (and_left _ _ _ (and_right _ _ _ HR))].
    eapply transport;[|exact (and_left _ _ _ (and_right _ _ _ HL))].
    split;[apply eq_reflexivity|split;[exact HI|exact tt]]. }
  eapply transitivity;[exact (and_left _ _ _ HL)|].
  eapply transitivity;[unfold unary;apply pair_equal;[apply eq_reflexivity|exact HE]|apply symmetry;exact (and_left _ _ _ HR)].
Defined.
Definition compare_right G W T j k i u v a b x (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HL:derives G (point T (Succ W) j k i u a b x))
  (HR:derives G (result W T k (Succ j) i v)) : derives G (Eq u v).
Proof.
  pose proof (push 3 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 W G _ HK) as Hcut.
  pose proof (push 3 W G _ HL) as Hleft;unfold raise in Hleft;rewrite point_rename in Hleft.
  unfold result in HR;eapply eliminate;[|exact HR].
  eapply values_equal;[apply under;exact Hmodel|apply under;exact Hcut|apply under;exact Hleft|apply here].
Defined.
Definition compare_results G W T j k i u v (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HL:derives G (result W T j k i u))
  (HR:derives G (result W T k (Succ j) i v)) : derives G (Eq u v).
Proof.
  pose proof (push 3 W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push 3 W G _ HK) as Hcut.
  pose proof (push 3 W G _ HR) as Hright;unfold raise in Hright;rewrite result_rename in Hright.
  unfold result in HL;eapply eliminate;[|exact HL].
  eapply compare_right;[apply under;exact Hmodel|apply under;exact Hcut|apply here|apply under;exact Hright].
Defined.
Definition variable_square G W T j k a i b c u v (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HN:derives G (fact T (Succ W) Natural [a;i]))
  (H1:derives G (fact T (Succ W) Shift [j;unary TVar a;b])) (H2:derives G (fact T (Succ W) Shift [k;b;u]))
  (H3:derives G (fact T (Succ W) Shift [k;unary TVar a;c])) (H4:derives G (fact T (Succ W) Shift [Succ j;c;v])) :
  derives G (Eq u v).
Proof.
  eapply compare_results;[exact HM|exact HK| |];eapply ArithmeticShiftIndexChain.two_shifts;
    [exact HM|exact HN|exact H1|exact H2|exact HM|exact HN|exact H3|exact H4].
Defined.
End ArithmeticShiftVariableSquare.
Print Assumptions ArithmeticShiftVariableSquare.variable_square.
