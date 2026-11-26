(** Close the physical descendant induction at every later beta. Its
    remaining source interface consists solely of matched query
    transports, including the actual earlier operand at selected leaves. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankStampShiftFrame
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta
 ArithmeticUniformSweepFamily ArithmeticFusedOccurrenceCopyRootedLayer ArithmeticFusedOccurrenceCopyRootedMatch ArithmeticFusedOccurrenceCopyRootedBinder ArithmeticFusedOccurrenceCopyRootedChildren ArithmeticFusedOccurrenceCopyRooted ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyShiftClosure ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticOffsetSubstitutionSetup ArithmeticLiftedPassEdges ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyActive ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand
 ArithmeticFusedOccurrenceCopyActiveChildren ArithmeticFusedOccurrenceCopyActiveOrigin ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyActiveRoutes
 ArithmeticFusedOccurrenceCopyShiftOrigin ArithmeticFusedOccurrenceCopyShiftChildren ArithmeticFusedOccurrenceCopyShiftLayer ArithmeticFusedOccurrenceCopyShiftReconstruction
 ArithmeticFusedOccurrenceCopyShiftSelected ArithmeticFusedOccurrenceCopyMatch ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyActiveDeadline
 ArithmeticUniformContractumSupply ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyRootedNode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rg:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape. Local Abbreviation cb0:=ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation observed:=ArithmeticFusedOccurrenceCopyDeep.observed. Local Abbreviation current:=ArithmeticFusedOccurrenceCopyShiftReconstruction.current.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation active:=ArithmeticFusedOccurrenceCopyActive.active. Local Abbreviation od:=ArithmeticFusedOccurrenceCopyOperand.motive.
Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings. Local Abbreviation args:=ArithmeticFusedOccurrenceCopyOperand.extras.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation kind:=ArithmeticFusedOccurrenceCopyShiftChildren.node.
Local Abbreviation maps:=ArithmeticFusedOccurrenceCopyActiveRoutes.maps.
Local Abbreviation site:=ArithmeticFusedOccurrenceCopyActiveRoutes.site. Local Abbreviation goal:=ArithmeticFusedOccurrenceCopyRootedLayer.goal.
Local Abbreviation old_rule:=ArithmeticFusedOccurrenceCopyMatch.old_rule. Local Abbreviation copied:=ArithmeticFusedOccurrenceCopyActiveChildren.copied.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].

Local Abbreviation ops:=ArithmeticFusedOccurrenceCopyRootedLayer.operators. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation pos:=ArithmeticFusedOccurrenceCopyRootedChildren.pos. Local Abbreviation rooms:=ArithmeticFusedOccurrenceCopyRootedChildren.rooms. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyPosition.model.
Definition policy G Q (p cb:fs) P (s r:fs) Z basis:=forall K f p' cb' P' s' r' Z' basis',ext G K f->
 (forall i,p' i=rn f(p i))->(forall i,cb' i=rn f(cb i))->P'=rg f P->(forall i,s' i=rn f(s i))->(forall i,r' i=rn f(r i))->
 Z'=rn f Z->(forall i,basis' i=rn f(basis i))->ops K Q p' cb' P' s' r' Z' basis'.
Definition lift G Q p cb P s r Z basis K f(mv:ext G K f)(pol:policy G Q p cb P s r Z basis):policy K Q(ren f p)(ren f cb)(rg f P)(ren f s)(ren f r)(rn f Z)(ren f basis).
Proof. intros J g p' cb' P' s' r' Z' basis' inner ep eb eP es er eZ eB.
 eapply(pol J(fun i=>g(f i))p' cb' P' s' r' Z' basis');[exact(ArithmeticRankedOccurrenceInduction.compose G K J f g mv inner)| | | | | | |].
 all:try solve[intro i;first[rewrite ep|rewrite eb|rewrite es|rewrite er|rewrite eB];unfold ren;apply rename_term_comp].
 - rewrite eP;unfold rg;rewrite ArithmeticOffsetSubstitutionSetup.map_parameters_compose;apply ArithmeticOffsetSubstitutionSetup.map_parameters_ext;intro t;apply rename_term_comp.
 - rewrite eZ;apply rename_term_comp.
Defined.
Definition transport_model G p Z K f(mv:ext G K f)(H:derives G(model(size(rank p))Z)):derives K(model(size(rank(ren f p)))(rn f Z)).
Proof. pose proof(mv _ H)as T;rewrite ArithmeticFusedOccurrenceCopyPosition.model_ren,ArithmeticFusedOccurrenceCopyRooted.size_ren,ArithmeticUniformStampObservers.rank_ren in T;exact T. Defined.
Definition transport_rooms G p basis K f(mv:ext G K f)(H:rooms G p basis):rooms K(ren f p)(ren f basis).
Proof. intros i h;rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(mv _(H i h)). Defined.
Definition at_selected G Q A p cb P s r v0 d b v z w Z basis
 (F:frame G p v0 s d r P)(V:derives G(call(observed A(fixed Q))p d v0 s r))(M:derives G(cm cb))
 (top:derives G(current p b v z))(kids:data G(shape b v)(pars p)z)(hit:derives G(picked cb(w 8)(w 0)))
 (stored:derives G(site(fixed Q)p cb P s r b v z w)):derives G(goal(fixed Q)p cb P s r Z basis b v z).
Proof.
 rewrite ArithmeticFusedOccurrenceCopyMatch.describe in stored;pose(mm:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 eapply ArithmeticFusedOccurrenceCopyRootedLayer.inherited;[get mm| |exact kids].
 eapply (ArithmeticFusedOccurrenceCopyShiftSelected.selected G(fixed Q)A p v0 s r P cb d(w 8)(z 1)(w 5)(w 6)(w 7)(w 0)(w 1)(source(shape b v)z)(stamp(shape b v)z)(z 0)(grade(shape b v)z)(flag(shape b v)));
 [exact F|exact V|exact M|get stored|get stored|exact hit|exact top|eapply ArithmeticFusedOccurrenceCopyShiftClosure.at_offset;[exact mm|eapply and_left;eapply ArithmeticUniformSweepBetaSource.family;exact F]].
Defined.
Theorem node G Q A p cb P s r v0 d b v z w Z basis
 (F:frame G p v0 s d r P)(V:derives G(call(observed A(fixed Q))p d v0 s r))(M:derives G(cm cb))(rules:policy G Q p cb P s r Z basis)
 (T:derives G(model(size(rank p))Z))(B:rooms G p basis)
 (position:derives G(pos Z p basis(w 9)(w 8)(w 0)(w 1)(source(shape b v)z)(stamp(shape b v)z)))
 (top:derives G(current p b v z))(kids:data G(shape b v)(pars p)z)(stored:derives G(site(fixed Q)p cb P s r b v z w)):derives G(goal(fixed Q)p cb P s r Z basis b v z).
Proof.
 pose (mm:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F);pose proof stored as material;rewrite ArithmeticFusedOccurrenceCopyMatch.describe in material.
 eapply (ArithmeticFusedOccurrenceCopyActiveOrigin.at_node G(pars p)cb(w 2)(Succ(z 1))(w 0)(w 1)(w 3)(w 4)(w 8)(w 5)(w 6)(kind b v)(z 2)(z 3)(stamp(shape b v)z));
 [get mm|eapply and_left;eapply and_left;exact material|exact M|destruct b,v;get material| |].
 - intros K f mv hit;rewrite ArithmeticFusedOccurrenceCopyRootedLayer.goal_ren.
   pose (F0:=ArithmeticUniformSweepBeta.lift G p v0 s d r P K f mv F);pose proof(mv _ V) as V0;rewrite ArithmeticLiftedPassEdges.call_ren in V0.
   pose proof(mv _ M) as M0;rewrite ArithmeticOccurrenceCopyDescent.models_ren in M0;pose proof(mv _ top) as t0;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.current_ren in t0.
   pose proof(mv _ stored)as st;rewrite ArithmeticFusedOccurrenceCopyActiveRoutes.site_ren in st.
   eapply (at_selected K Q A(ren f p)(ren f cb)(rg f P)(ren f s)(ren f r)v0(rn f d)b v(ren f z)(ren f w)(rn f Z)(ren f basis)F0 V0 M0);[exact t0|exact(ArithmeticFusedOccurrenceCopyShiftReconstruction.lift_data G p b v z K f mv kids)|exact hit|exact st].
 - intros K f ov o mv;cbn zeta;intros ed en et el eg eh inputs;rewrite ArithmeticFusedOccurrenceCopyRootedLayer.goal_ren.
   pose(pf:=ren f p);pose(cbf:=ren f cb);pose(Pf:=rg f P);pose(sf:=ren f s);pose(rf:=ren f r);pose(zf:=ren f z);pose(wf:=ren f w).
   pose (F0:=ArithmeticUniformSweepBeta.lift G p v0 s d r P K f mv F);pose proof(mv _ M) as M0;rewrite ArithmeticOccurrenceCopyDescent.models_ren in M0.
   pose proof(mv _ top) as t0;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.current_ren in t0;pose proof(mv _ stored)as st;rewrite ArithmeticFusedOccurrenceCopyActiveRoutes.site_ren in st.
   rewrite ArithmeticFusedOccurrenceCopyMatch.match_kind in et,el,eg,eh,inputs.
   assert (data0:data K(old_rule b v ov)(pars pf)o).
   { destruct b,v,ov;destruct inputs as [l r0];split;unfold left,right,entry in *;cbn [pars];unfold pf;rewrite <-ArithmeticUniformStampObservers.rank_ren;assumption. }
   pose proof(mv _ position)as pos0;rewrite ArithmeticFusedOccurrenceCopyRootedBinder.pos_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in pos0.
   eapply (ArithmeticFusedOccurrenceCopyRootedMatch.kept K Q pf v0 sf rf Pf cbf(rn f d)b v zf wf ov o(rn f Z)(ren f basis) F0 M0);[exact(transport_model G p Z K f mv T)|exact(transport_rooms G p basis K f mv B)|eapply(rules K f);first[exact mv|reflexivity]|exact t0|exact(ArithmeticFusedOccurrenceCopyShiftReconstruction.lift_data G p b v z K f mv kids)|exact st|exact pos0|exact ed|exact en|exact et|exact el|exact eg|exact eh|exact data0].
Qed.
End ArithmeticFusedOccurrenceCopyRootedNode.
Print Assumptions ArithmeticFusedOccurrenceCopyRootedNode.node.
