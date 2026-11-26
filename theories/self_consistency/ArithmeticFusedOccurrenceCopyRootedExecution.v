(** A registered beta checks its whole output by structural induction.
    Its remaining application transport has the original body, its
    actual output, and the same source prefix address for both. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedCompactRows ArithmeticRankedSubstitutionNodeData ArithmeticRankStampShiftFrame
 ArithmeticStampGuardCompaction ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticUniformRankedNodes ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta
 ArithmeticUniformContractumSupply ArithmeticLiftedPassStorage ArithmeticLiftedPassEdges ArithmeticLiftedPassInvariant ArithmeticOccurrenceCopyDescent ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyActive ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyActiveRoutes
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopySweep ArithmeticFusedSelectedOrigins ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyBetaEdge
 ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyRooted ArithmeticFusedOccurrenceCopyRootedSite ArithmeticFusedOccurrenceCopyRootedChildren ArithmeticFusedOccurrenceCopyRootedLayer
 ArithmeticFusedOccurrenceCopyRootedNode ArithmeticFusedOccurrenceCopyMatch ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyRootedExecution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rg:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation env:=ArithmeticFusedOccurrenceCopyRootedSite.env. Local Abbreviation slots:=ArithmeticFusedOccurrenceCopyActiveSite.slots. Local Abbreviation aux:=ArithmeticFusedOccurrenceCopyRootedSite.aux.
Local Abbreviation op:=ArithmeticFusedOccurrenceCopyOperand.motive. Local Abbreviation args:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation active:=ArithmeticFusedOccurrenceCopyRooted.active.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape. Local Abbreviation orig:=ArithmeticFusedOccurrenceCopyRootedChildren.pos. Local Abbreviation rooms:=ArithmeticFusedOccurrenceCopyRootedChildren.rooms.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation goal:=ArithmeticFusedOccurrenceCopyRootedLayer.goal. Local Abbreviation site:=ArithmeticFusedOccurrenceCopyActiveRoutes.site.
Local Abbreviation model:=ArithmeticFusedOccurrenceCopyPosition.model. Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size. Local Abbreviation pol:=ArithmeticFusedOccurrenceCopyRootedNode.policy.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation observed:=ArithmeticFusedOccurrenceCopyDeep.observed.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation obs:=ArithmeticFusedOccurrenceCopyInduction.observer. Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyRooted.motive.
Local Abbreviation pack:=ArithmeticFusedOccurrenceCopyInduction.pack. Local Abbreviation tm:=ArithmeticFusedOccurrenceCopyRooted.body. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Definition fields cb P(s r:fs) Z (b:fs):=slots cb(aux(args P(s 1)(r 6)(r 7)(s 7))Z(b 0)(b 1)(b 2)(b 3)).
Definition local p cb P(s r:fs) Z (b:fs):=env p cb(args P(s 1)(r 6)(r 7)(s 7))Z(b 0)(b 1)(b 2)(b 3).
Lemma local_ren p cb P s r Z b f i:ren f(local p cb P s r Z b)i=local(ren f p)(ren f cb)(rg f P)(ren f s)(ren f r)(rn f Z)(ren f b)i.
Proof.
 unfold local,env,ArithmeticFusedOccurrenceCopyActiveSite.settings;rewrite ArithmeticFusedOccurrenceCopyInduction.pack_ren;destruct i as[|[|[|[|j]]]];try reflexivity.
 unfold pack;destruct(j <? 4+11)eqn:B;[|reflexivity];apply Nat.ltb_lt in B;do 15(destruct j as[|j];[reflexivity|]);lia.
Qed.
Definition describe Q p cb P s r Z basis b v z w:
 tm Q op(local p cb P s r Z basis)(z 1)(source(shape b v)z)(stamp(shape b v)z)w=
 And(site Q p cb P s r b v z w)(orig Z p basis(w 9)(w 8)(w 0)(w 1)(source(shape b v)z)(stamp(shape b v)z)).
Proof.
 rewrite ArithmeticFusedOccurrenceCopyMatch.describe;unfold tm,ArithmeticFusedOccurrenceCopyRooted.track,ArithmeticFusedOccurrenceCopyActive.body,ArithmeticFusedOccurrenceCopyMatch.material.
 pose(e:=local p cb P s r Z basis);assert(E:forall i,obs 15 e i=p i)by(apply ArithmeticFusedOccurrenceCopyInduction.recover).
 rewrite(ArithmeticUniformSweepActions.row_ext _ p _ _ _ _ _ _ E),(ArithmeticFusedOccurrenceCopyTreeLive.good_ext _ _ p _ _ _ E).
 unfold ArithmeticUniformStampObservers.guard_size,ArithmeticStampGuardCompaction.size,rank;fold e;repeat rewrite E;reflexivity.
Qed.
Definition unpack G Q p cb P s r Z basis b v z(H:derives G(goal Q p cb P s r Z basis b v z)):
 ArithmeticFusedOccurrenceCopyInduction.layer G Q(mark Q op)15 p(fields cb P s r Z basis)b v z.
Proof. split;[destruct b,v;eapply and_left;exact H|destruct b,v;first[exact tt|eapply and_right;exact H]]. Defined.
Theorem coverage G Q A p cb P s r Z basis v0 d (F:frame G p v0 s d r P)(V:derives G(call(observed A(fixed Q))p d v0 s r))
 (M:derives G(cm cb))(T:derives G(model(size(rank p))Z))(B:rooms G p basis)(rules:pol G Q p cb P s r Z basis):
 ArithmeticFusedOccurrenceCopyInduction.coverage G(fixed Q)(mark(fixed Q)op)15 p(fields cb P s r Z basis).
Proof.
 intros K f b v z mv;cbn zeta;intros top tests kids on.
 set(pf:=ren f p);set(cbf:=ren f cb);set(Pf:=rg f P);set(sf:=ren f s);set(rf:=ren f r);set(Zf:=rn f Z);set(Bf:=ren f basis).
 assert(fields0:forall i,ren f(fields cb P s r Z basis)i=fields cbf Pf sf rf Zf Bf i).
 { intro i;do 15(destruct i as[|i];[reflexivity|]);destruct i;reflexivity. }
 assert(eqe:forall i,pack 15 pf(ren f(fields cb P s r Z basis))i=local pf cbf Pf sf rf Zf Bf i).
 { intros [|[|[|[|i]]]];try reflexivity;unfold local,env,ArithmeticFusedOccurrenceCopyActiveSite.settings,pack;replace (4+11)%nat with 15 by reflexivity;destruct(Nat.ltb i 15)eqn:v0b;[apply fields0|reflexivity]. }
 change(derives K(active(fixed Q)op(pack 15 pf(ren f(fields cb P s r Z basis)))(z 1)(source(shape b v)z)(stamp(shape b v)z)))in on.
 rewrite(ArithmeticFusedOccurrenceCopyRooted.active_ext _ _ _ _ _ _ _ eqe)in on.
 assert(proved:derives K(goal(fixed Q)pf cbf Pf sf rf Zf Bf b v z)).
 { eapply ArithmeticFusedOccurrenceCopyRooted.open_active;[exact on|];intros J g w mg evidence.
   rewrite ArithmeticFusedOccurrenceCopyRootedLayer.goal_ren;rewrite (ArithmeticFusedOccurrenceCopyRooted.body_ext _ _ _ _ _ _ _ _ w(local_ren pf cbf Pf sf rf Zf Bf g)(fun i _=>eq_refl)),ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in evidence.
   change (rn g(z 1)) with ((ren g z)1) in evidence.
   rewrite(describe(fixed Q)(ren g pf)(ren g cbf)(rg g Pf)(ren g sf)(ren g rf)(rn g Zf)(ren g Bf)b v(ren g z)w)in evidence.
   pose(F0:=ArithmeticUniformSweepBeta.lift G p v0 s d r P K f mv F);pose(F1:=ArithmeticUniformSweepBeta.lift K pf v0 sf(rn f d)rf Pf J g mg F0).
   pose proof(mv _ V)as v0r;rewrite ArithmeticLiftedPassEdges.call_ren in v0r;pose proof(mg _ v0r)as v1;rewrite ArithmeticLiftedPassEdges.call_ren in v1.
   pose proof(mv _ M)as m0;rewrite ArithmeticOccurrenceCopyDescent.models_ren in m0;pose proof(mg _ m0)as m1;rewrite ArithmeticOccurrenceCopyDescent.models_ren in m1.
   change(derives K(ArithmeticFusedOccurrenceCopyShiftReconstruction.current pf b v z))in top.
   pose proof(mg _ top)as top';rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.current_ren in top'.
   eapply(ArithmeticFusedOccurrenceCopyRootedNode.node J Q A(ren g pf)(ren g cbf)(rg g Pf)(ren g sf)(ren g rf)v0(rn g(rn f d))b v(ren g z)w(rn g Zf)(ren g Bf)F1 v1 m1).
   - eapply ArithmeticFusedOccurrenceCopyRootedNode.lift;[exact mg|eapply ArithmeticFusedOccurrenceCopyRootedNode.lift;[exact mv|exact rules]].
   - eapply ArithmeticFusedOccurrenceCopyRootedNode.transport_model;[exact mg|eapply ArithmeticFusedOccurrenceCopyRootedNode.transport_model;[exact mv|exact T]].
   - eapply ArithmeticFusedOccurrenceCopyRootedNode.transport_rooms;[exact mg|eapply ArithmeticFusedOccurrenceCopyRootedNode.transport_rooms;[exact mv|exact B]].
   - eapply and_right;exact evidence.
   - exact top'.
   - exact(ArithmeticFusedOccurrenceCopyShiftReconstruction.lift_data K pf b v z J g mg kids).
   - eapply and_left;exact evidence. }
 destruct(unpack K(fixed Q)pf cbf Pf sf rf Zf Bf b v z proved)as [children head].
 split;[|exact head];apply and_intro;destruct b,v;unfold ArithmeticFusedOccurrenceCopyInduction.child;cbn [ArithmeticRankedOccurrenceInduction.test mark];rewrite(ArithmeticFusedOccurrenceCopyRooted.active_ext _ _ _ _ _ _ _ eqe);first[eapply and_left;exact children|eapply and_right;exact children].
Qed.
End ArithmeticFusedOccurrenceCopyRootedExecution.
Print Assumptions ArithmeticFusedOccurrenceCopyRootedExecution.coverage.
