(** Construct a binary substitution from the actual old and inserted child
    facts. The binder link is proved from the old replacement's insertion. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticShiftNodeView ArithmeticSubstitutionNodeView ArithmeticScopeViews
  ArithmeticScopeWeakeningSteps ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticShiftNodeSquare ArithmeticSubstitutionConstructors
  ArithmeticSubstitutionTransportCarrier ArithmeticSubstitutionTransportLinks ArithmeticSubstitutionTransportLeaves ArithmeticSubstitutionLowerSyntax.
Module ArithmeticSubstitutionLowerNodeValues.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticSubstitutionLowerSyntax.ArithmeticSubstitutionLowerSyntax.
Definition values_complete G q B R V U Z S W T n j k u v a b s x h c d ub e f aa bb vb
  (MR:derives G (model B R (Succ B)))
  (MU:derives G (model V U (Succ V)))
  (MS:derives G (model Z S (Succ Z)))
  (MT:derives G (model W T (Succ W)))
  (CV:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V))
  (CZ:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
  (CW:derives G (Le (ArithmeticSubstitutionTransportCarrier.limit Z) W))
  (HJ:derives G (Le k j))
  (HK:derives G (Le j n))
  (HS:derives G (fact R (Succ B) Scope [Succ n;binary (tag q) a b]))
  (HU:derives G (fact U (Succ V) Scope [n;u]))
  (HV:derives G (fact S (Succ Z) Shift [k;u;v]))
  (HA:derives G (at_code B R V U Z S W T a))
  (HB:derives G (at_code B R V U Z S W T b))
  (SP:derives G (ArithmeticSubstitutionNodeView.point q R (Succ B) j u a b s c d ub))
  (LP:derives G (ArithmeticShiftNodeView.point q S (Succ Z) k c d x e f))
  (IP:derives G (ArithmeticShiftNodeView.point q S (Succ Z) k a b h aa bb))
  (HW:derives G (Le (invoke Substitute [Succ j;v;h;x]) W))
  (HF:derives G (fact S (Succ Z) Shift [next q k;ub;vb])) :
  derives G (fact T (Succ W) Substitute [Succ j;v;h;x]).
Proof.
  pose proof (and_left _ _ _ (and_right _ _ _ SP)) as HLU.
  pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ SP))) as HAS.
  pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ SP))) as HBS.
  pose proof (and_left _ _ _ (and_right _ _ _ LP)) as HAX.
  pose proof (and_right _ _ _ (and_right _ _ _ LP)) as HBX.
  pose proof (and_left _ _ _ (and_right _ _ _ IP)) as HAH.
  pose proof (and_right _ _ _ (and_right _ _ _ IP)) as HBH.
  pose proof (ArithmeticScopeViews.node_children G q B R (Succ n) a b MR HS) as Hchildren.
  assert (HN:derives G (Le (Succ n) B)) by (apply reflects;exact (field_bound G R (Succ B) Scope [Succ n;binary (tag q) a b] 0 HS)).
  pose proof (ArithmeticSubstitutionTransportCarrier.source_capacity G B V Z CV CZ) as CB.
  pose proof (ArithmeticSubstitutionTransportLinks.replacement_scope G q B R V U n u ub MR MU CV HN HU HLU) as Hscope.
  pose proof (ArithmeticSubstitutionTransportLinks.complete_link G q B R V U Z S n k u ub v vb MR MU MS CV CZ HN (transitive G k j n HJ HK) HU HLU HV HF) as Hlink.
  assert (HL:derives G (ArithmeticSubstitutionBinaryConstructors.link q T (Succ W) v vb)).
  { destruct q;cbn [ArithmeticSubstitutionBinaryConstructors.link] in Hlink |- *;try exact Hlink;
      exact (ArithmeticSubstitutionTransportCarrier.target_fact G Z S W T Shift [Zero;v;vb] MS MT CW Hlink). }
  eapply ArithmeticSubstitutionTransportLeaves.values_transport;[eapply and_left;exact IP|eapply and_left;exact LP|].
  eapply ArithmeticSubstitutionConstructors.node;[exact MT|exact HL| | |].
  - eapply use_at;[exact HA|exact CB|exact HJ|exact HK|eapply and_left;exact Hchildren|exact HU|exact HAS|exact HV|exact HAX|exact HAH].
  - rewrite ArithmeticShiftNodeSquare.next_succ.
    eapply use_at;[exact HB|exact CB|apply ArithmeticScopeWeakeningSteps.next_monotone;exact HJ|
      apply ArithmeticScopeWeakeningSteps.next_monotone;exact HK| |exact Hscope|exact HBS|exact HF|exact HBX|exact HBH].
    destruct q;exact (and_right _ _ _ Hchildren).
  - exact (ArithmeticSubstitutionTransportLeaves.values_bound G W (Succ j) v h x _ _ (and_left _ _ _ IP) (and_left _ _ _ LP) HW).
Defined.
End ArithmeticSubstitutionLowerNodeValues.
Print Assumptions ArithmeticSubstitutionLowerNodeValues.values_complete.
