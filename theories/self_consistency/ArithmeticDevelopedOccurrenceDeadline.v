(** The paid deadline at an actual selected source. Allocate the two pass
    graphs in the four reserved coordinates while keeping the original
    declaration map, both query books and their free-variable valuation. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticLiftedPassStorage ArithmeticLiftedPassSupply ArithmeticLiftedPassInvariant ArithmeticUniformHistoryStamp ArithmeticNormalHistorySyntax
 ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedLive ArithmeticFusedSelectedQueryStart ArithmeticFusedSelectedQueryPolicy
 ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyDeadline
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticDevelopedDeadline ArithmeticParallelPassObservation ArithmeticDomainSyntax.
Module ArithmeticDevelopedOccurrenceDeadline.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation active:=ArithmeticFusedSelectedQueryStart.active. Local Abbreviation stamp:=ArithmeticFusedSelectedLive.exact_stamp.
Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed. Local Abbreviation gate:=ArithmeticFusedSelectedQueryPolicy.gate.
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live. Local Abbreviation lexical:=ArithmeticFusedSelectedOrigins.motive.
Local Abbreviation observed:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Definition fill (p q:fs) C Z i:=match i with 11=>q 2|12=>q 1|13=>C|14=>Z|_=>p i end.
Theorem allocate G p q n t l d g h A w HA X (L:derives G(active p q d n t g))(S:derives G(stamp p d n t l g h))
 (E:derives G(allowed(gate A w HA)p q))
 (go:forall J f C Z (v:=fill(ren f p)(ren f q)C Z),mv G J f->derives J(ready v(ren f q))->
 derives J(active v(ren f q)(rn f d)(rn f n)(rn f t)(rn f g))->derives J(stamp v(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h))->
 derives J(allowed(gate A w HA)v(ren f q))->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(ArithmeticLiftedPassSupply.allocate G p q X);intros J f C Z m supply.
 pose proof(m _ L)as active0;rewrite ArithmeticFusedSelectedQueryStart.active_ren in active0.
 pose proof(m _ S)as mark0;rewrite ArithmeticFusedSelectedLive.exact_stamp_ren in mark0.
 pose(raw:=and_right _ _ _ mark0).
 pose(lex:=ArithmeticFusedSelectedOrigins.origin_out _ _ _ _ _ _ _ (and_right _ _ _ raw)).
 pose(v:=fill(ren f p)(ren f q)C Z).
 assert(mark1:derives J(stamp v(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h))).
 { apply and_intro;[exact(and_left _ _ _ mark0)|apply and_intro;[exact(and_left _ _ _ raw)|apply ArithmeticFusedSelectedOrigins.origin_in;exact lex]]. }
 pose(old:=and_left _ _ _ (and_right _ _ _ active0)).
 pose(ranges:=imp_elim _ _ _ (and_right _ _ _ old)(eq_reflexivity J (Succ(Succ Zero)))).
 eapply(go J f C Z m);[exact supply| |exact mark1|].
 - apply and_intro;[exact(and_left _ _ _ active0)|apply and_intro].
   + apply ArithmeticFusedSelectedOrigins.enabled;[exact(and_left _ _ _ ranges)|exact(and_right _ _ _ ranges)].
   + eapply ArithmeticUniformHistoryStamp.pack;[exact(and_left _ _ _ mark1)|exact(and_right _ _ _ mark1)].
 - pose proof(m _ E)as law;rewrite ArithmeticUniformSweepSite.allowed_ren in law;exact law.
Qed.
Theorem at_source G Q P K p q n t end0 len H d mark cap g flag u X (R:ArithmeticFusedOccurrenceCopyDeadline.reconstruction Q P)
 (L:derives G(active p q cap n t g))(S:derives G(stamp p cap n t mark g flag))
 (E:derives G(allowed P p q))(F:derives G(ready p q))(tree:derives G(good Q p n t mark))
 (M:derives G(conditions K))(D:derives G(hist(q 0)(q 5)n t end0 len H))(time:derives G(Le cap len))
 (rd:derives G(read K n t d u))(go:ArithmeticDevelopedDeadline.result G q end0 len H cap u X):derives G X.
Proof.
 eapply(ArithmeticDevelopedDeadline.paid G (observed Q P)K p q n t end0 len H d g cap u X);[exact(ArithmeticFusedOccurrenceCopyDeadline.rules Q P R)|exact M|exact(and_left _ _ _ L)| |exact D| |exact time|exact rd|exact go].
 - apply ArithmeticFusedOccurrenceCopyPolicy.permit;[eapply and_left;eapply and_right;exact L|exact E|exact F].
 - pose(marked:=and_right _ _ _ S).
   eapply(ArithmeticUniformHistoryStamp.pack _ _ _ _ _ _ mark _ flag);[exact(and_left _ _ _ S)|apply and_intro;[exact(and_left _ _ _ marked)|]].
   apply ArithmeticLiftedPassInvariant.origin_in,ArithmeticFusedOccurrenceCopySweep.origin_in,ArithmeticFusedOccurrenceCopyDeep.install;
   [apply ArithmeticFusedOccurrenceCopyPolicy.origin_in;exact(and_right _ _ _ marked)|exact tree].
Qed.
End ArithmeticDevelopedOccurrenceDeadline.
Print Assumptions ArithmeticDevelopedOccurrenceDeadline.allocate.
Print Assumptions ArithmeticDevelopedOccurrenceDeadline.at_source.
