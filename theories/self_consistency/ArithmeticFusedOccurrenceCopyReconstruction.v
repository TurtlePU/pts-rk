(** Close the physical descendant induction at every later beta. Its
    remaining source interface consists solely of matched query
    transports, including the actual earlier operand at selected leaves. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankStampShiftFrame
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta
 ArithmeticOffsetSubstitutionSetup ArithmeticLiftedPassEdges ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyActive ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand
 ArithmeticFusedOccurrenceCopyActiveChildren ArithmeticFusedOccurrenceCopyActiveOrigin ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyActiveRoutes
 ArithmeticFusedOccurrenceCopyShiftOrigin ArithmeticFusedOccurrenceCopyShiftChildren ArithmeticFusedOccurrenceCopyShiftLayer ArithmeticFusedOccurrenceCopyShiftReconstruction
 ArithmeticFusedOccurrenceCopyShiftSelected ArithmeticFusedOccurrenceCopyMatch ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyActiveDeadline
 ArithmeticUniformContractumSupply ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyReconstruction.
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
Local Abbreviation policy:=ArithmeticFusedOccurrenceCopyActiveRoutes.live. Local Abbreviation maps:=ArithmeticFusedOccurrenceCopyActiveRoutes.maps.
Local Abbreviation site:=ArithmeticFusedOccurrenceCopyActiveRoutes.site. Local Abbreviation goal:=ArithmeticFusedOccurrenceCopyActiveLayer.goal.
Local Abbreviation old_rule:=ArithmeticFusedOccurrenceCopyMatch.old_rule. Local Abbreviation copied:=ArithmeticFusedOccurrenceCopyActiveChildren.copied.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition at_selected G Q A p cb P s r v0 d b v z w
 (F:frame G p v0 s d r P)(V:derives G(call(observed A Q)p d v0 s r))(M:derives G(cm cb))(rules:maps G Q p cb P s r)
 (top:derives G(current p b v z))(kids:data G(shape b v)(pars p)z)(hit:derives G(picked cb(w 8)(w 0)))
 (stored:derives G(site Q p cb P s r b v z w)):derives G(goal Q p cb P s r b v z).
Proof.
 pose (transfers:=ArithmeticFusedOccurrenceCopyActiveRoutes.selected G Q p cb P s r rules b v z w top stored hit).
 clearbody transfers;rewrite ArithmeticFusedOccurrenceCopyMatch.describe in stored;pose (mm:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 eapply ArithmeticFusedOccurrenceCopyActiveLayer.inherited;[get mm| |exact kids].
 eapply (ArithmeticFusedOccurrenceCopyShiftSelected.selected G Q A p v0 s r P cb d(w 8)(z 1)(w 5)(w 6)(w 7)(w 0)(w 1)(source(shape b v)z)(stamp(shape b v)z)(z 0)(grade(shape b v)z)(flag(shape b v)));
 [exact F|exact V|exact M|get stored|get stored|exact hit|exact top|exact transfers].
Defined.
Theorem node G Q A p cb P s r v0 d b v z w
 (F:frame G p v0 s d r P)(V:derives G(call(observed A Q)p d v0 s r))(M:derives G(cm cb))(rules:policy G Q p cb P s r)
 (top:derives G(current p b v z))(kids:data G(shape b v)(pars p)z)(stored:derives G(site Q p cb P s r b v z w)):derives G(goal Q p cb P s r b v z).
Proof.
 pose (mm:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F);pose proof stored as material;rewrite ArithmeticFusedOccurrenceCopyMatch.describe in material.
 eapply (ArithmeticFusedOccurrenceCopyActiveOrigin.at_node G(pars p)cb(w 2)(Succ(z 1))(w 0)(w 1)(w 3)(w 4)(w 8)(w 5)(w 6)(kind b v)(z 2)(z 3)(stamp(shape b v)z));
 [get mm|eapply and_left;eapply and_left;exact material|exact M|destruct b,v;get material| |].
 - intros K f mv hit;rewrite ArithmeticFusedOccurrenceCopyActiveLayer.goal_ren.
   pose (F0:=ArithmeticUniformSweepBeta.lift G p v0 s d r P K f mv F);pose proof(mv _ V) as V0;rewrite ArithmeticLiftedPassEdges.call_ren in V0.
   pose proof(mv _ M) as M0;rewrite ArithmeticOccurrenceCopyDescent.models_ren in M0;pose proof(mv _ top) as t0;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.current_ren in t0.
   pose proof(mv _ stored)as st;rewrite ArithmeticFusedOccurrenceCopyActiveRoutes.site_ren in st.
   eapply (at_selected K Q A(ren f p)(ren f cb)(rg f P)(ren f s)(ren f r)v0(rn f d)b v(ren f z)(ren f w)F0 V0 M0);[eapply(rules K f);first[exact mv|reflexivity]|exact t0|exact(ArithmeticFusedOccurrenceCopyShiftReconstruction.lift_data G p b v z K f mv kids)|exact hit|exact st].
 - intros K f ov o mv;cbn zeta;intros ed en et el eg eh inputs;rewrite ArithmeticFusedOccurrenceCopyActiveLayer.goal_ren.
   pose(pf:=ren f p);pose(cbf:=ren f cb);pose(Pf:=rg f P);pose(sf:=ren f s);pose(rf:=ren f r);pose(zf:=ren f z);pose(wf:=ren f w).
   pose (F0:=ArithmeticUniformSweepBeta.lift G p v0 s d r P K f mv F);pose proof(mv _ M) as M0;rewrite ArithmeticOccurrenceCopyDescent.models_ren in M0.
   pose proof(mv _ top) as t0;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.current_ren in t0;pose proof(mv _ stored)as st;rewrite ArithmeticFusedOccurrenceCopyActiveRoutes.site_ren in st.
   rewrite ArithmeticFusedOccurrenceCopyMatch.match_kind in et,el,eg,eh,inputs.
   assert (data0:data K(old_rule b v ov)(pars pf)o).
   { destruct b,v,ov;destruct inputs as [l r0];split;unfold left,right,entry in *;cbn [pars];unfold pf;rewrite <-ArithmeticUniformStampObservers.rank_ren;assumption. }
   eapply (ArithmeticFusedOccurrenceCopyMatch.kept K Q pf v0 sf rf Pf cbf(rn f d)b v zf wf ov o F0 M0);[eapply(rules K f);first[exact mv|reflexivity]|exact t0|exact(ArithmeticFusedOccurrenceCopyShiftReconstruction.lift_data G p b v z K f mv kids)|exact st|exact ed|exact en|exact et|exact el|exact eg|exact eh|exact data0].
Qed.
Theorem coverage G Q A p v0 s r P d C h out
 (F:frame G p v0 s d r P)(V:derives G(call(observed A Q)p d v0 s r))
 (cp:derives G(cert(worker p s r d)C out h))(rules:policy G Q p(cb0 p s r d C)P s r):
 ArithmeticFusedOccurrenceCopyActiveDeadline.coverage G Q p s r P d C.
Proof.
 pose(cb:=cb0 p s r d C);pose(M:=and_left _ _ _ (ArithmeticFusedOccurrenceCopyBetaEdge.inner G p d v0 s r P C out h F cp)).
 intros K f b v z mv;cbn zeta;intros top tests kids on.
 set(pf:=ren f p);set(cbf:=ren f cb);set(Pf:=rg f P);set(sf:=ren f s);set(rf:=ren f r).
 assert (eqs:forall i,ren f(ArithmeticFusedOccurrenceCopyActiveDeadline.fields p s r P d C)i=
 ArithmeticFusedOccurrenceCopyActiveSite.slots cbf(args Pf(sf 1)(rf 6)(rf 7)(sf 7))i).
 { intro i;do 10(destruct i as [|i];[reflexivity|]);destruct i;reflexivity. }
 assert (eqe:forall i,ArithmeticFusedOccurrenceCopyInduction.pack 10 pf(ren f(ArithmeticFusedOccurrenceCopyActiveDeadline.fields p s r P d C))i=settings 6 pf cbf(args Pf(sf 1)(rf 6)(rf 7)(sf 7))i).
 { intros [|[|[|[|i]]]];try reflexivity;unfold settings,ArithmeticFusedOccurrenceCopyInduction.pack;replace (4+6)%nat with 10 by reflexivity;destruct(Nat.ltb i 10);[apply eqs|reflexivity]. }
 change (derives K(active Q od 10(ArithmeticFusedOccurrenceCopyInduction.pack 10 pf(ren f(ArithmeticFusedOccurrenceCopyActiveDeadline.fields p s r P d C)))(z 1)(source(shape b v)z)(stamp(shape b v)z))) in on.
 rewrite (ArithmeticFusedOccurrenceCopyActive.active_ext Q od 10 _ _ _ _ _ eqe) in on.
 assert (proved:derives K(goal Q pf cbf Pf sf rf b v z)).
 { eapply ArithmeticFusedOccurrenceCopyActive.open_active;[exact on|];intros J g w mg evidence.
   rewrite ArithmeticFusedOccurrenceCopyActiveLayer.goal_ren;rewrite (ArithmeticFusedOccurrenceCopyActive.body_ext Q od 10 _ _ _ _ _ _ w
   (ArithmeticFusedOccurrenceCopyActiveChildren.fields_ren pf cbf sf rf Pf g)(fun i _=>eq_refl)),ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in evidence.
   pose(F0:=ArithmeticUniformSweepBeta.lift G p v0 s d r P K f mv F);pose(F1:=ArithmeticUniformSweepBeta.lift K pf v0 sf(rn f d)rf Pf J g mg F0).
   pose proof(mv _ V)as v0r;rewrite ArithmeticLiftedPassEdges.call_ren in v0r;pose proof(mg _ v0r)as v1;rewrite ArithmeticLiftedPassEdges.call_ren in v1.
   pose proof(mv _ M)as m0;rewrite ArithmeticOccurrenceCopyDescent.models_ren in m0;pose proof(mg _ m0)as m1;rewrite ArithmeticOccurrenceCopyDescent.models_ren in m1.
   change(derives K(current pf b v z)) in top;pose proof(mg _ top)as top';rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.current_ren in top'.
   eapply (node J Q A(ren g pf)(ren g cbf)(rg g Pf)(ren g sf)(ren g rf)v0(rn g(rn f d))b v(ren g z)w F1 v1 m1).
   - eapply ArithmeticFusedOccurrenceCopyActiveRoutes.lift;[exact mg|eapply ArithmeticFusedOccurrenceCopyActiveRoutes.lift;[exact mv|exact rules]].
   - exact top'.
   - exact(ArithmeticFusedOccurrenceCopyShiftReconstruction.lift_data K pf b v z J g mg kids).
   - exact evidence. }
 destruct (ArithmeticFusedOccurrenceCopyActiveLayer.unpack K Q pf cbf Pf sf rf b v z proved) as [children head].
 split;[|exact head];apply and_intro;destruct b,v;unfold ArithmeticFusedOccurrenceCopyInduction.child;cbn [ArithmeticRankedOccurrenceInduction.test ArithmeticFusedOccurrenceCopyActive.motive];rewrite (ArithmeticFusedOccurrenceCopyActive.active_ext Q od 10 _ _ _ _ _ eqe);first[eapply and_left;exact children|eapply and_right;exact children].
Qed.
End ArithmeticFusedOccurrenceCopyReconstruction.
Print Assumptions ArithmeticFusedOccurrenceCopyReconstruction.coverage.
