(** Fixed data for induction over the first physical copy. The local
    price callback is requested only at a genuinely selected variable
    in an original application, with the typed prefix at its real depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticRankStampShiftSupply ArithmeticOffsetGradeRecovery
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedOffsetPrefix ArithmeticOffsetSubstitutionSetup ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteAlternatives
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedOperandLookup ArithmeticFusedSelectedContext
 ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedPathSite ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedIndexedTable
 ArithmeticFusedSelectedIndexedPath ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedIndexedFinite ArithmeticFusedSelectedIndexedActivation ArithmeticSourceStageSelection
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedBasis.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation mod0:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation rank:=ArithmeticRankedRedexCases.entry. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation Q:=(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive).
Local Abbreviation ask:=(ArithmeticFusedOccurrenceCopyRequests.key Q true). Local Abbreviation good:=(ArithmeticFusedOccurrenceCopyTreeLive.good Q).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Definition prices G X P w p:=forall K f N E b c n x fn arg T o,mv G K f->derives K(orig(ren f X)N E fn arg T o)->
 derives K(anchor(ren f X)(rp f P)(rr f w)N E b c n x)->derives K(picked(box(rr f w))c fn)->derives K(ask(rr f p)(rn f(w 3))(rn f(w 5))(rn f(w 6))(o 3)(o 5)).
Record basis G X Z P w p A B h0 rootT:=Basis {
 originals:derives G(ready X); signed:derives G(mod0 X Z); physical:derives G(models p);
 funds:derives G(ArithmeticFusedSelectedPathStart.funded X P w); copy:derives G(cm(box w)); path:derives G(ArithmeticFusedSelectedIndexedPath.resources X w);
 queries:derives G(ArithmeticFusedSelectedIndexedTable.book X Z P w(p 29)); limit:p 30=cap X w;
 active:derives G(ArithmeticFusedSelectedIndexedActivation.book X Z P w A); offsets:derives G(model(ArithmeticFusedSelectedPathSite.offset_table(pars p)P B));
 previous:derives G(rank(pars p)Zero(w 3)(w 5)(w 6)(w 7)h0); tree:derives G(good p(w 3)(w 5)(w 6));
 root_type:derives G(ty(obs X)(w 0)(w 1)(w 12)rootT); request:prices G X P w p
}.
Definition lift G X Z P w p A B h0 rootT K f(m:mv G K f)(H:basis G X Z P w p A B h0 rootT):
 basis K(ren f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rn f A)(rn f B)(rn f h0)(rn f rootT).
Proof.
 destruct H as [mx sz px fd cb path0 table price chart off row tree0 bas get];constructor.
 - pose proof(m _ mx)as h;rewrite ArithmeticSelectedStampLeaves.ready_ren in h;exact h.
 - pose proof(m _ sz)as h;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in h;exact h.
 - pose proof(m _ px)as h;rewrite ArithmeticUniformStampObservers.models_ren in h;exact h.
 - pose proof(m _ fd)as h;rewrite ArithmeticFusedSelectedPathStart.funded_ren in h;exact h.
 - pose proof(m _ cb)as h;rewrite ArithmeticOccurrenceCopyDescent.models_ren in h;exact h.
 - pose proof(m _ path0)as h;rewrite ArithmeticFusedSelectedIndexedPath.resources_ren in h;exact h.
 - pose proof(m _ table)as h;rewrite ArithmeticFusedSelectedIndexedTable.book_ren in h;exact h.
 - change(rn f(p 30)=cap(ren f X)(rr f w));rewrite price,ArithmeticFusedSelectedQueryTable.cap_ren;reflexivity.
 - pose proof(m _ chart)as h;unfold ArithmeticFusedSelectedIndexedActivation.book in h;rewrite ArithmeticFusedSelectedIndexedFinite.book_ren in h;exact h.
 - pose proof(m _ off)as h;unfold model,ArithmeticFusedSelectedPathSite.offset_table,ArithmeticOffsetGradeRecovery.table in h|-*;cbn [pars] in h|-*;
   rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticRankStampShiftSupply.size_rename,ArithmeticUniformStampObservers.rank_ren in h;exact h.
 - pose proof(m _ row)as h;unfold rank in h;cbn[pars]in h;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticUniformStampObservers.rank_ren in h;exact h.
 - pose proof(m _ tree0)as h;rewrite ArithmeticFusedOccurrenceCopyTreeLive.good_ren in h;exact h.
 - pose proof(m _ bas)as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in h;exact h.
 - intros J g N E b c n x fn arg T o more loc at0 hit;pose(fg:=fun j=>g(f j)).
   pose(eq:=fun (s:fs) j=>rename_term_comp(s j)g f).
   rewrite ren_comp in loc,at0;rewrite ArithmeticFusedSelectedPathStart.rp_comp in at0.
   unfold anchor,ArithmeticFusedSelectedContext.state in at0;unfold rr in at0;rewrite !rename_term_comp in at0.
   unfold picked in hit;rewrite(ArithmeticOccurrenceRouteAlternatives.branch_ext _ true (box(rr g(rr f w)))(box(rr fg w)))in hit by (intro j;apply eq).
   unfold ask,ArithmeticFusedOccurrenceCopyRequests.key;rewrite(ArithmeticRankedOccurrenceInduction.test_ext _ (rr g(rr f p))(rr fg p))by(apply eq).
   unfold rr;rewrite !rename_term_comp;eapply(get J fg N E b c n x fn arg T o);[exact(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)|exact loc|exact at0|exact hit].
Qed.
Definition current G X P w p N E b c n x fn arg T o (H:prices G X P w p)(O:derives G(orig X N E fn arg T o))(S:derives G(anchor X P w N E b c n x)):
 derives G(Imp(picked(box w)c fn)(ask p(w 3)(w 5)(w 6)(o 3)(o 5))).
Proof.
 apply imp_intro;pose(id:=fun i:nat=>i);match goal with |-derives (?a::?K) _=>pose(J:=a::K)end.
 assert(m:mv G J id)by(intros B b0;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact b0).
 pose proof(m _ O)as oo;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in oo.
 pose proof(m _ S)as ss;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in ss.
 assert(ch:derives J(rename_formula id(picked(box w)c fn)))by(rewrite ArithmeticInductionSyntax.rename_identity;apply here).
 rewrite ArithmeticFusedOccurrenceCopyChoice.picked_ren in ch.
 pose(pr:=H J id(rn id N)(rn id E)(rn id b)(rn id c)(rn id n)(rn id x)(rn id fn)(rn id arg)(rn id T)(rr id o)m oo ss ch).
 change(derives J(ArithmeticRankedOccurrenceInduction.test Q p Zero(w 3)(w 5)(w 6)(o 3)(o 5))).
 rewrite <-(ArithmeticInductionSyntax.rename_identity (ArithmeticRankedOccurrenceInduction.test Q p Zero(w 3)(w 5)(w 6)(o 3)(o 5))).
 rewrite ArithmeticRankedOccurrenceInduction.test_rename;exact pr.
Qed.
End ArithmeticFusedSelectedIndexedBasis.
Print Assumptions ArithmeticFusedSelectedIndexedBasis.lift.
