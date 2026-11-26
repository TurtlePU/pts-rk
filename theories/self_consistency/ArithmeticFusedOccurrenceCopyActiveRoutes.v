(** The source queries left by the actual beta reconstruction. A
    retained constructor transfers the function query forwards or its
    lambda query backwards. A selected variable uses these two rules
    at the matched original nodes of its actual shifted operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankStampShiftFrame ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionNodeData ArithmeticUniformRankedNodes
 ArithmeticOffsetSubstitutionSetup ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyActive ArithmeticFusedOccurrenceCopyActiveSite
 ArithmeticFusedOccurrenceCopyActiveChildren ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyShiftLayer
 ArithmeticFusedOccurrenceCopyShiftSelected ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyActiveRoutes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankStampShiftFrame ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation rg:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation loc:=ArithmeticFusedOccurrenceCopyActiveLayer.location. Local Abbreviation route:=ArithmeticFusedOccurrenceCopyActiveLayer.route.
Local Abbreviation args:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation od:=ArithmeticFusedOccurrenceCopyOperand.motive.
Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings. Local Abbreviation body:=ArithmeticFusedOccurrenceCopyActive.body.
Local Abbreviation current:=ArithmeticFusedOccurrenceCopyShiftReconstruction.current. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation shifts:=ArithmeticFusedOccurrenceCopyShiftLayer.routes. Local Abbreviation fields:=ArithmeticFusedOccurrenceCopyShiftSelected.fields.
Definition site Q p cb P (s r:fs) b v (z w:fs):=body Q od 10(settings 6 p cb(args P(s 1)(r 6)(r 7)(s 7)))(z 1)(source(shape b v)z)(stamp(shape b v)z)w.
Lemma site_ren Q p cb P s r b v z w f:rename_formula f(site Q p cb P s r b v z w)=site Q(ren f p)(ren f cb)(rg f P)(ren f s)(ren f r)b v(ren f z)(ren f w).
Proof. unfold site;rewrite ArithmeticFusedOccurrenceCopyActive.body_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename;apply ArithmeticFusedOccurrenceCopyActive.body_ext;[apply ArithmeticFusedOccurrenceCopyActiveChildren.fields_ren|reflexivity]. Qed.
Record maps G Q p cb P s r:=Maps{
 retained:forall b v z f x j i fl xl cap fg fh xg xh k y l g,
 loc G Q p cb P s r b v z f x j i fl xl cap fg fh xg xh k y l g->route G Q p b v z f x j i fl xl xg;
 selected:forall b v z w,derives G(current p b v z)->derives G(site Q p cb P s r b v z w)->
 derives G(picked cb(w 8)(w 0))->shifts G Q p(fields P(w 8))
}.
Definition live G Q (p cb:fs) P (s r:fs):=forall K f p' cb' P' s' r',ext G K f->
 (forall i,p' i=rn f(p i))->(forall i,cb' i=rn f(cb i))->P'=rg f P->
 (forall i,s' i=rn f(s i))->(forall i,r' i=rn f(r i))->maps K Q p' cb' P' s' r'.
Definition lift G Q p cb P s r K f(mv:ext G K f)(policy:live G Q p cb P s r):live K Q(ren f p)(ren f cb)(rg f P)(ren f s)(ren f r).
Proof.
 intros J g p' cb' P' s' r' inner ep eb eP es er.
 eapply (policy J(fun i=>g(f i))p' cb' P' s' r');[exact (ArithmeticRankedOccurrenceInduction.compose G K J f g mv inner)| | | | |].
 all:try solve[intro i;first[rewrite ep|rewrite eb|rewrite es|rewrite er];unfold ren;apply rename_term_comp].
 rewrite eP;unfold rg;rewrite ArithmeticOffsetSubstitutionSetup.map_parameters_compose;apply ArithmeticOffsetSubstitutionSetup.map_parameters_ext;intro t;apply rename_term_comp.
Defined.
End ArithmeticFusedOccurrenceCopyActiveRoutes.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveRoutes.lift.
