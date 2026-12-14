(** Choose the original product sites once, outside the family binder.
    Its two codomain sites are then arbitrary. All four returned model
    widths and codes are covered by the same comparison digit allocation. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceStageTyping Require ScopedSorts CodomainProjection.
From ManuscriptUntaggedEquality Require Sites Family StagePacket OpeningModels ProjectionPrices.
From AgreementIntegration Require AgreementOpeningFrame AgreementProjectedRows.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi).
Local Abbreviation bill:=(ArithmeticTermTowerBounds.iterate ProjectionPrices.storage).
Local Ltac move_pi lemma m D result:=pose proof(m _ D)as result;rewrite lemma in result;rewrite !ArithmeticBinaryConstructors.binary_rename in result.
Section Models.
Variables (G:list formula)(e p q:nat->term)(z n x y u v:term).
Context (tab:derives G(Sites.tables e))(fund:AgreementProjectedRows.supply G p)(opening:AgreementOpeningFrame.opening G p q)
 (rw:derives G(Le(e 2)z))(sw:derives G(Le(e 4)z))(pr:derives G(Le z(p 2)))(ps:derives G(Le z(p 0)))
 (packet:derives G(StagePacket.packet e z n(pi x y)(pi u v))).
Lemma selected h a k b (L:derives G(Sites.site e n(pi x y)h a))(R:derives G(Sites.site e n(pi u v)k b)):
 derives G(Family.family e(q 13)(q 14)(q 13)(Succ n)y v).
Proof.
 apply Family.introduce;intros J f h1 s h2 t m left right.
 pose proof(m _ tab)as T;rewrite Sites.tables_ren in T.
 move_pi Sites.site_ren m L X. move_pi Sites.site_ren m R U. move_pi StagePacket.packet_ren m packet D.
 exact(CodomainProjection.at_sites J _ (act f p)(act f q) _ _ _ _ _ _ _ _ _ _ _ _ _ _ T
 (AgreementProjectedRows.move _ _ _ _ m fund)(AgreementOpeningFrame.move_opening _ _ _ _ _ m opening)
 (m _ pr)(m _ ps)(m _ rw)(m _ sw)D X U left right).
Qed.
End Models.
Lemma right G e p q z n x y u v h a (tab:derives G(Sites.tables e))
 (fund:AgreementProjectedRows.supply G p)(opening:AgreementOpeningFrame.opening G p q)
 (rw:derives G(Le(e 2)z))(sw:derives G(Le(e 4)z))(pr:derives G(Le z(p 2)))(ps:derives G(Le z(p 0)))
 (packet:derives G(StagePacket.packet e z n(pi x y)(pi u v)))
 (L:derives G(Sites.site e n(pi x y)h a))(R:derives G(ScopedSorts.choice e n(pi u v))):
 derives G(Family.family e(q 13)(q 14)(q 13)(Succ n)y v).
Proof.
 eapply ScopedSorts.take;[exact R|];intros J f k b m chosen;rewrite Family.family_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename in chosen.
 pose proof(m _ tab)as T;rewrite Sites.tables_ren in T.
 move_pi Sites.site_ren m L X. move_pi StagePacket.packet_ren m packet D.
 eapply(selected J _ (act f p)(act f q));[exact T|exact(AgreementProjectedRows.move _ _ _ _ m fund)|
 exact(AgreementOpeningFrame.move_opening _ _ _ _ _ m opening)|exact(m _ rw)|exact(m _ sw)|
 exact(m _ pr)|exact(m _ ps)|exact D|exact X|exact chosen].
Qed.
Lemma family G e p q z n x y u v (tab:derives G(Sites.tables e))
 (fund:AgreementProjectedRows.supply G p)(opening:AgreementOpeningFrame.opening G p q)
 (rw:derives G(Le(e 2)z))(sw:derives G(Le(e 4)z))(pr:derives G(Le z(p 2)))(ps:derives G(Le z(p 0)))
 (packet:derives G(StagePacket.packet e z n(pi x y)(pi u v)))
 (L:derives G(ScopedSorts.choice e n(pi x y)))(R:derives G(ScopedSorts.choice e n(pi u v))):
 derives G(Family.family e(q 13)(q 14)(q 13)(Succ n)y v).
Proof.
 eapply ScopedSorts.take;[exact L|];intros J f h a m chosen;rewrite Family.family_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename in chosen.
 pose proof(m _ tab)as T;rewrite Sites.tables_ren in T.
 move_pi ScopedSorts.moved m R U. move_pi StagePacket.packet_ren m packet D.
 eapply(right J _ (act f p)(act f q));[exact T|exact(AgreementProjectedRows.move _ _ _ _ m fund)|
 exact(AgreementOpeningFrame.move_opening _ _ _ _ _ m opening)|exact(m _ rw)|exact(m _ sw)|
 exact(m _ pr)|exact(m _ ps)|exact D|exact chosen|exact U].
Qed.
Theorem allocated G e z n x y u v (tab:derives G(Sites.tables e))(rw:derives G(Le(e 2)z))(sw:derives G(Le(e 4)z))
 (packet:derives G(StagePacket.packet e z n(pi x y)(pi u v)))
 (L:derives G(ScopedSorts.choice e n(pi x y)))(R:derives G(ScopedSorts.choice e n(pi u v))):
 derives G(StagePacket.packet e(bill z)(Succ n)y v).
Proof.
 eapply(OpeningModels.for_comparison G z);intros J f p q m ps pr fund op fits.
 pose(a:=fun i=>nth i[q 8;q 9;q 13;q 14]Zero).
 rewrite StagePacket.packet_ren,ArithmeticTermTowerBounds.iterate_rename.
 eapply(StagePacket.put _ _ a).
 - intros [|[|[|[|i]]]] hi;try lia;first[exact(fits 4 ltac:(lia))|exact(fits 5 ltac:(lia))|exact(fits 6 ltac:(lia))|exact(fits 7 ltac:(lia))].
 - pose proof(m _ tab)as T;rewrite Sites.tables_ren in T.
   move_pi ScopedSorts.moved m L X. move_pi ScopedSorts.moved m R U. move_pi StagePacket.packet_ren m packet D.
   apply and_intro;[exact(AgreementOpeningFrame.opening_raw _ _ _ op)|].
   apply and_intro;[exact(AgreementOpeningFrame.output _ _ _ op)|].
   eapply(family J _ p q);[exact T|exact fund|exact op|exact(m _ rw)|exact(m _ sw)|rewrite pr;apply reflexive|
   rewrite ps;apply reflexive|exact D|exact X|exact U].
Qed.
Print Assumptions allocated.
