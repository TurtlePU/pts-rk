(** Open just the three tagger packets the principal redex reads. *)
From Stdlib Require Import List.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets RuleStorage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn:=rename_term.
Local Abbreviation ready:=RuleStorage.ready.
Theorem three G W K d b q Z
 (dom:derives G(TagPackets.packet W K d))(body:derives G(TagPackets.packet W K b))(operand:derives G(TagPackets.packet W K q))
 (use:forall J f,mv G J f->forall A ma t mt u mu,
  ready J(rn f W)(rn f K)(rn f d)A ma->ready J(rn f W)(rn f K)(rn f b)t mt->
  ready J(rn f W)(rn f K)(rn f q)u mu->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(TagInductionRules.two _ _ _ _ _ _ dom body);intros J f m A ma t mt first second.
 pose proof(m _ operand)as packet;rewrite TagPackets.packet_ren in packet.
 eapply(TagPackets.open_packet _ _ _ _ _ packet);intros I g more u mu last.
 pose(D:=TagInductionRules.move_ready _ _ _ _ _ _ _ _ more first).
 pose(B:=TagInductionRules.move_ready _ _ _ _ _ _ _ _ more second).
 rewrite !ArithmeticEquality.rename_term_comp in D,B,last.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;exact(use I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)_ _ _ _ _ _ D B last).
Qed.
