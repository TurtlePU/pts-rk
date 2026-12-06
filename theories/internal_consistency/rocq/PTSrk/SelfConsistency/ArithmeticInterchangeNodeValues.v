(** The binary interchange step consumes literal child views. Its only
    newly constructed fact is the bounded replacement link, derived here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticShiftNodeView ArithmeticSubstitutionNodeView
  ArithmeticShiftNodeSquare ArithmeticInterchangeCarrier ArithmeticInterchangeSyntax.
Module ArithmeticInterchangeNodeValues.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticInterchangeSyntax.ArithmeticInterchangeSyntax.
Definition values_equal G q B S W T j k u v a b s x h y c d ub e f aa bb g l vb
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (ArithmeticInterchangeCarrier.limit B) W)) (HK:derives G (Le j k))
  (HV:derives G (fact T (Succ W) Shift [k;u;v]))
  (HA:derives G (at_code B S (Succ B) T (Succ W) a)) (HB:derives G (at_code B S (Succ B) T (Succ W) b))
  (SP:derives G (ArithmeticSubstitutionNodeView.point q S (Succ B) j u a b s c d ub))
  (LP:derives G (ArithmeticShiftNodeView.point q S (Succ B) k c d x e f))
  (IP:derives G (ArithmeticShiftNodeView.point q S (Succ B) (Succ k) a b h aa bb))
  (YP:derives G (ArithmeticSubstitutionNodeView.point q S (Succ B) j v aa bb y g l vb)) : derives G (Eq x y).
Proof.
  pose proof (and_left _ _ _ (and_right _ _ _ SP)) as HLU.
  pose proof (and_left _ _ _ (and_right _ _ _ YP)) as HLV.
  pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ SP))) as HAS.
  pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ SP))) as HBS.
  pose proof (and_left _ _ _ (and_right _ _ _ LP)) as HAX.
  pose proof (and_right _ _ _ (and_right _ _ _ LP)) as HBX.
  pose proof (and_left _ _ _ (and_right _ _ _ IP)) as HAH.
  pose proof (and_right _ _ _ (and_right _ _ _ IP)) as HBH.
  pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ YP))) as HAY.
  pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ YP))) as HBY.
  assert (Hlink:derives G (fact T (Succ W) Shift [next q k;ub;vb])).
  { eapply ArithmeticInterchangeCarrier.complete_link;[exact HC|exact MS|exact MT| | | |exact HV|exact HLU|exact HLV].
    - apply reflects;exact (field_bound G S (Succ B) Shift [Succ k;a;aa] 0 HAH).
    - apply reflects;exact (field_bound G S (Succ B) Substitute [next q j;ub;b;d] 1 HBS).
    - apply reflects;exact (field_bound G S (Succ B) Substitute [next q j;vb;bb;l] 1 HBY). }
  eapply ArithmeticEquality.transitivity;[eapply and_left;exact LP|].
  eapply ArithmeticEquality.transitivity;[apply binary_equal|apply symmetry;eapply and_left;exact YP].
  - eapply use_at;[exact HA|exact HK|exact HAS|exact HAX|exact HV|exact HAH|exact HAY].
  - rewrite ArithmeticShiftNodeSquare.next_succ in HBH.
    eapply use_at;[exact HB| |exact HBS|exact HBX|exact Hlink|exact HBH|exact HBY].
    destruct q;cbn [next];try apply successor_monotone;exact HK.
Defined.
End ArithmeticInterchangeNodeValues.
Print Assumptions ArithmeticInterchangeNodeValues.values_equal.
