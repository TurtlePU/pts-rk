(** Allocate the common endpoint tables once, after the checker holding
    the constructed formations has been paid for. *)
From Stdlib Require Import Lia.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormationHeight Require Depth.
From ManuscriptUntaggedEquality Require Import Occurrence.
From ManuscriptUntaggedEquality Require SourceBase SourceAmbient SourceSeed SourceDigit PriorOccurrence.
From ManuscriptPassSize Require SourceSlots.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTermTowerBounds
 ArithmeticSourceWindowBudget ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticSourceModelWitnesses
 ArithmeticDomainSyntax ArithmeticEquality ArithmeticSuccessorDeductions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation pos:=SourceSlots.source.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation raw W R:=(model W R(Succ W)).
Theorem prepare G (e:nat->term) earlier seed Z (raw0:derives G(raw(e 0)(e 1)))
 (depth:derives G(Depth.model(e 18)(e 19)))
 (sg:derives G(ArithmeticTowerSyntax.segment(e 11)(e 12)(e 13)(e 14)))
 (last:derives G(Le(Occurrence.position e(e 8))(e 11)))
 (before:derives G(Le earlier(pos(e 15)(e 10)Zero)))
 (known:derives G(digit(e 14)(e 13)earlier seed))(width:derives G(Le(e 0)seed))
 (use:forall J f Tag R H v,mv G J f->
  derives J(Resources.data(SourceSeed.params(act f e)Tag R H v))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(first:=transitive _ _ _ _ (SourceDigit.monotone G(e 15)(e 10) _ _
   (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G(e 8))))last).
 eapply(ArithmeticSourceModelWitnesses.with_digit G _ _ _ _ (Occurrence.position e Zero) _ sg first).
 intros I f v m _ receipt.
 pose proof(m _ sg)as segment;rewrite ArithmeticTowerRowSyntax.segment_rename in segment.
 pose proof(m _ before)as order;cbn[rename_formula]in order;rewrite PriorOccurrence.pos_ren in order.
 pose proof(m _ known)as old;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in old.
 pose proof(m _ first)as fits;cbn[rename_formula]in fits;unfold Occurrence.position in fits,receipt;rewrite PriorOccurrence.pos_ren in fits,receipt.
 assert(price:derives I(Le(SourceBase.bound(rn f(e 0)))v)).
 { eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact(m _ width)|].
   eapply ArithmeticSourceWindowBudget.repeated;[exact segment| |exact fits|exact old|exact receipt].
   eapply transitive;[exact(SourceSeed.advance_monotone 1032 _ _ _ order)|apply SourceDigit.distance;vm_compute;lia]. }
 eapply(SourceBase.allocate I(rn f(e 0)));intros J g Tag R H u ready _ rc _.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use J (fun i=>g(f i)) Tag R H (rn g v)(Supply.join _ _ _ _ _ m u)).
 pose(k:=fun i=>g(f i)). pose(mv':=Supply.join _ _ _ _ _ m u).
 pose proof(mv' _ raw0)as src;rewrite model_rename in src.
 pose proof(mv' _ depth)as dims;rewrite Depth.model_ren in dims.
 pose proof(mv' _ sg)as tower;rewrite ArithmeticTowerRowSyntax.segment_rename in tower.
 pose proof(mv' _ last)as limit;cbn[rename_formula]in limit;unfold Occurrence.position in limit;rewrite PriorOccurrence.pos_ren in limit.
 pose proof(u _ receipt)as d;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,PriorOccurrence.pos_ren in d.
 pose proof(u _ price)as bill;cbn[rename_formula]in bill;unfold SourceBase.bound in bill;rewrite ArithmeticTermTowerBounds.iterate_rename in bill.
 unfold Resources.data,SourceAmbient.initial,SourceAmbient.room,SourceSeed.params,Occurrence.sites,Occurrence.position,act.
 apply and_intro;[exact src|]. apply and_intro;[exact dims|]. apply and_intro;[exact tower|].
 apply and_intro;[exact limit|]. rewrite <-(ArithmeticEquality.rename_term_comp(e 0)g f).
 apply and_intro;[exact ready|]. apply and_intro;[repeat rewrite ArithmeticEquality.rename_term_comp in d;exact d|].
 pose(Q:=rn g(rn f(e 0))).
 pose(wf:=ArithmeticTermTowerBounds.height_monotone 768 1024 ltac:(lia) J Q).
 pose(w:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 1024 1032 ltac:(lia) J Q)bill).
 apply and_intro;[exact(transitive _ _ _ _ (SourceBase.fee J Q)wf)|].
 exact(and_intro _ _ _ (SourceBase.fee J Q)(and_intro _ _ _ w
   (and_intro _ _ _ (transitive _ _ _ _ rc bill)(transitive _ _ _ _ wf w)))).
Qed.
Print Assumptions prepare.
