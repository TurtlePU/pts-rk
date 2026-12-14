(** Ordered insertion squares at all three annotated binary constructors.
    Only the two strict source-child induction conclusions are used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticSuccessorDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticShiftSquareSyntax
  ArithmeticShiftNodeChainSyntax ArithmeticShiftNodeChain.
Module ArithmeticShiftNodeSquare.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticShiftSquareSyntax.ArithmeticShiftSquareSyntax
  ArithmeticShiftNodeChainSyntax.ArithmeticShiftNodeChainSyntax.
Lemma next_succ q j : next q (Succ j)=Succ (next q j).
Proof. destruct q;reflexivity. Qed.
Definition values_equal G q W T j k a b u v x1 y1 z1 w1 x2 y2 z2 w2
  (HK:derives G (Le k j)) (HA:derives G (at_code W T (Succ W) a)) (HB:derives G (at_code W T (Succ W) b))
  (HL:derives G (point q T (Succ W) j k a b u x1 y1 z1 w1))
  (HR:derives G (point q T (Succ W) k (Succ j) a b v x2 y2 z2 w2)) : derives G (Eq u v).
Proof.
  assert (HE1:derives G (Eq z1 z2)).
  { eapply use_at;[exact HA|exact HK|exact (and_left _ _ _ (and_right _ _ _ HL))|
      exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HL))))|
      exact (and_left _ _ _ (and_right _ _ _ HR))|
      exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HR))))]. }
  assert (HE2:derives G (Eq w1 w2)).
  { eapply use_at;[exact HB| |exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HL)))|
      exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HL))))|
      exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HR)))|].
    - destruct q;try apply successor_monotone;exact HK.
    - rewrite <-next_succ;exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HR)))). }
  eapply transitivity;[exact (and_left _ _ _ HL)|].
  eapply transitivity;[apply binary_equal;[exact HE1|exact HE2]|apply symmetry;exact (and_left _ _ _ HR)].
Defined.
Definition compare_right G q W T j k a b u v x y z w
  (HK:derives G (Le k j)) (HA:derives G (at_code W T (Succ W) a)) (HB:derives G (at_code W T (Succ W) b))
  (HL:derives G (point q T (Succ W) j k a b u x y z w))
  (HR:derives G (result q W T k (Succ j) a b v)) : derives G (Eq u v).
Proof.
  pose proof (push 4 W G _ HK) as Hcut.
  pose proof (push 4 W G _ HA) as Hfirst;unfold raise in Hfirst;rewrite at_rename in Hfirst.
  pose proof (push 4 W G _ HB) as Hsecond;unfold raise in Hsecond;rewrite at_rename in Hsecond.
  pose proof (push 4 W G _ HL) as Hleft;unfold raise in Hleft;rewrite point_rename in Hleft.
  unfold result in HR;eapply eliminate;[|exact HR].
  eapply values_equal;[apply under;exact Hcut|apply under;exact Hfirst|apply under;exact Hsecond|
    apply under;exact Hleft|apply here].
Defined.
Definition compare_results G q W T j k a b u v
  (HK:derives G (Le k j)) (HA:derives G (at_code W T (Succ W) a)) (HB:derives G (at_code W T (Succ W) b))
  (HL:derives G (result q W T j k a b u)) (HR:derives G (result q W T k (Succ j) a b v)) : derives G (Eq u v).
Proof.
  pose proof (push 4 W G _ HK) as Hcut.
  pose proof (push 4 W G _ HA) as Hfirst;unfold raise in Hfirst;rewrite at_rename in Hfirst.
  pose proof (push 4 W G _ HB) as Hsecond;unfold raise in Hsecond;rewrite at_rename in Hsecond.
  pose proof (push 4 W G _ HR) as Hright;unfold raise in Hright;rewrite result_rename in Hright.
  unfold result in HL;eapply eliminate;[|exact HL].
  eapply compare_right;[apply under;exact Hcut|apply under;exact Hfirst|apply under;exact Hsecond|
    apply here|apply under;exact Hright].
Defined.
Definition node_square G q W T j k a b x y u v (HM:derives G (model W T (Succ W)))
  (HK:derives G (Le k j)) (HA:derives G (at_code W T (Succ W) a)) (HB:derives G (at_code W T (Succ W) b))
  (H1:derives G (fact T (Succ W) Shift [j;binary (tag q) a b;x])) (H2:derives G (fact T (Succ W) Shift [k;x;u]))
  (H3:derives G (fact T (Succ W) Shift [k;binary (tag q) a b;y])) (H4:derives G (fact T (Succ W) Shift [Succ j;y;v])) :
  derives G (Eq u v).
Proof.
  eapply compare_results;[exact HK|exact HA|exact HB| |];eapply ArithmeticShiftNodeChain.two_shifts;
    [exact HM|exact H1|exact H2|exact HM|exact H3|exact H4].
Defined.
End ArithmeticShiftNodeSquare.
Print Assumptions ArithmeticShiftNodeSquare.node_square.
