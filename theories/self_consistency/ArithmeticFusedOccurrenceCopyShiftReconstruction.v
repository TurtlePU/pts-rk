(** Structural reconstruction for an arbitrarily shifted operand. Every
    nonleaf in the new tree is joined to the original rank row by
    inversion of its actual offset and its unchanged literal stamp. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankStampShiftFrame ArithmeticRankedOccurrenceInduction ArithmeticRankedSubstitutionNodeData ArithmeticOffsetShiftProgram ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticFusedOccurrenceCopyTreeView ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyShiftActive
 ArithmeticFusedOccurrenceCopyShiftChildren ArithmeticFusedOccurrenceCopyShiftPrices ArithmeticFusedOccurrenceCopyShiftOrigin ArithmeticFusedOccurrenceCopyShiftLayer
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyShiftReconstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation tables:=ArithmeticFusedOccurrenceCopyShiftPrices.tables.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape. Local Abbreviation kind:=ArithmeticFusedOccurrenceCopyShiftChildren.node.
Local Abbreviation ranked:=ArithmeticFusedOccurrenceCopyShiftOrigin.ranked. Local Abbreviation active:=ArithmeticFusedOccurrenceCopyShiftActive.active.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation pack:=(ArithmeticFusedOccurrenceCopyInduction.pack 6).
Local Abbreviation obs:=(ArithmeticFusedOccurrenceCopyInduction.observer 6). Local Abbreviation moved:=ArithmeticFusedOccurrenceCopyShiftActive.moved.
Local Abbreviation scoped:=ArithmeticFusedOccurrenceCopyShiftActive.scoped. Local Abbreviation goal:=ArithmeticFusedOccurrenceCopyShiftLayer.goal.
Local Abbreviation rules:=ArithmeticFusedOccurrenceCopyShiftLayer.routes. Local Abbreviation loc:=ArithmeticFusedOccurrenceCopyShiftLayer.location.
Local Abbreviation tag0:=ArithmeticFusedOccurrenceCopyTreeView.tag. Local Abbreviation body:=ArithmeticFusedOccurrenceCopyShiftActive.body.
Definition current p b v (s:fs):=entry(pars p)(s 0)(s 1)(source(shape b v)s)(stamp(shape b v)s)(grade(shape b v)s)(flag(shape b v)).
Lemma ent_ren p d n t l g h f:rename_formula f(entry(pars p)d n t l g h)=entry(pars(ren f p))(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h).
Proof. unfold entry;cbn [pars];rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Lemma tables_ren p a f:rename_formula f(tables p a)=tables(ren f p)(ren f a).
Proof. unfold tables,model_at;cbn [rename_formula pars];rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticUniformStampObservers.rank_ren,ArithmeticCheckerFacts.model_rename,ArithmeticOffsetShiftProgram.model_rename;reflexivity. Qed.
Lemma current_ren p b v s f:rename_formula f(current p b v s)=current(ren f p)b v(ren f s).
Proof. unfold current;rewrite ent_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename;reflexivity. Qed.
Definition lift_data G p b v s K f(mv:ext G K f)(D:data G(shape b v)(pars p)s):data K(shape b v)(pars(ren f p))(ren f s).
Proof.
 destruct b,v;destruct D as [l r];split;match goal with |-left _ _ _ _=>pose proof(mv _ l) as h|_=>pose proof(mv _ r) as h end;unfold left,right in h;rewrite ent_ren in h;exact h.
Defined.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem matched G Q p a b v s n t d g h k
 (M:derives G(tables p a))(pol:rules G Q p a)(root:derives G(current p b v s))(kids:data G(shape b v)(pars p)s)
 (rank:derives G(entry(pars p)d n t(stamp(shape b v)s)g h))(original:derives G(good Q p n t(stamp(shape b v)s)))
 (depth:derives G(Eq(s 1)(Add n(a 5))))(B:derives G(Le k n))
 (shifted:derives G(moved(pack p a)k t(source(shape b v)s)))(sc:derives G(scoped(pack p a)(s 1)(source(shape b v)s))):
 derives G(goal Q p a b v s).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyShiftOrigin.at_node G(pars p)(a 2)(a 3)(a 4)d n t(stamp(shape b v)s)g h k(a 5)(kind b v)(s 2)(s 3));
 [get M|exact rank|get M|destruct b,v;exact shifted|].
 intros K f old z mv;cbn zeta;intros en et el data0 l r;rewrite ArithmeticFusedOccurrenceCopyShiftLayer.goal_ren.
 pose(pf:=ren f p);pose(af:=ren f a);pose(sf:=ren f s);pose(q:=ranked(kind b v)old).
 pose proof(mv _ M) as mm;rewrite tables_ren in mm;pose proof(mv _ root) as top;rewrite current_ren in top.
 pose proof(mv _ original) as tree;rewrite ArithmeticFusedOccurrenceCopyTreeLive.good_ren,ArithmeticRankStampShiftFrame.stamp_rename in tree.
 pose proof(mv _ sc) as scope;unfold scoped in scope;rewrite ArithmeticCheckerFacts.fact_rename in scope;cbn [map] in scope;rewrite ArithmeticRankStampShiftFrame.source_rename in scope.
 rewrite ArithmeticRankStampShiftFrame.stamp_rename in el.
 assert (L:derives K(Eq(z 4)(sf 4))) by (destruct b,v,old;eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;exact el).
 assert (R:derives K(Eq(z 5)(sf 5))) by (destruct b,v,old;eapply ArithmeticPairDeductions.second;eapply ArithmeticPairDeductions.second;exact el).
 assert (decs:loc K Q pf af b v sf(z 1)(z 2)(z 3)(z 0)(z 6)(first_flag q z)(z 7)(second_flag q z)(rn f k)).
 { constructor.
   - exact top.
   - exact (lift_data G p b v s K f mv kids).
   - eapply ArithmeticFusedOccurrenceCopyTreeLive.change;[apply symmetry;exact en|apply symmetry;destruct b,v,old;exact et|apply eq_reflexivity|exact tree].
   - assert (O:derives K(entry(pars pf)(z 0)(z 1)(z 2)(z 4)(z 6)(first_flag q z))).
     { unfold entry;cbn [pars];unfold pf;rewrite <-ArithmeticUniformStampObservers.rank_ren;destruct b,v,old;exact(fst data0). }
     eapply ArithmeticFactTransport.transport;[|exact O];repeat first[split|apply eq_reflexivity|exact L|exact tt].
   - assert (O:derives K(entry(pars pf)(z 0)(ArithmeticFusedOccurrenceCopyTreeView.next b(z 1))(z 3)(z 5)(z 7)(second_flag q z))).
     { unfold entry;cbn [pars];unfold pf;rewrite <-ArithmeticUniformStampObservers.rank_ren;destruct b,v,old;exact(snd data0). }
     eapply ArithmeticFactTransport.transport;[|exact O];repeat first[split|apply eq_reflexivity|exact R|exact tt].
   - eapply transitivity;[exact(mv _ depth)|apply addition;[apply symmetry;exact en|apply eq_reflexivity]].
   - eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact en|exact(mv _ B)].
   - exact l.
   - destruct b,v;exact r.
   - exact scope. }
 eapply (ArithmeticFusedOccurrenceCopyShiftLayer.at_node K Q pf af b v sf(z 1)(z 2)(z 3)(z 0)(z 6)(first_flag q z)(z 7)(second_flag q z)(rn f k)mm decs).
 eapply (pol K f pf af mv (fun i=>eq_refl)(fun i=>eq_refl));exact decs.
Qed.
Theorem activated G Q p a b v s (M:derives G(tables p a))(pol:rules G Q p a)
 (root:derives G(current p b v s))(kids:data G(shape b v)(pars p)s)
 (on:derives G(active Q(pack p a)(s 1)(source(shape b v)s)(stamp(shape b v)s))):derives G(goal Q p a b v s).
Proof.
 eapply ArithmeticFusedOccurrenceCopyShiftActive.open_active;[exact on|];intros K f z mv data0.
 rewrite ArithmeticFusedOccurrenceCopyShiftLayer.goal_ren;pose(pf:=ren f p);pose(af:=ren f a);pose(sf:=ren f s).
 rewrite (ArithmeticFusedOccurrenceCopyShiftActive.body_ext Q _ (pack pf af) _ _ _ _ z (ArithmeticFusedOccurrenceCopyInduction.pack_ren 6 p a f)(fun i _=>eq_refl)),ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in data0.
 pose proof(mv _ M) as mm;rewrite tables_ren in mm;pose proof(mv _ root) as top;rewrite current_ren in top.
 assert (eqp:forall i,obs(pack pf af)i=pf i) by apply ArithmeticFusedOccurrenceCopyInduction.recover.
 unfold body in data0;rewrite (ArithmeticFusedOccurrenceCopyTreeLive.good_ext _ _ pf _ _ _ eqp) in data0.
 eapply (matched K Q pf af b v sf(z 0)(z 1)(z 2)(z 3)(z 4)(z 5)mm(ArithmeticFusedOccurrenceCopyShiftLayer.lift G Q p a K f mv pol) top (lift_data G p b v s K f mv kids));try (get data0).
Qed.
Theorem run G Q p a d n t l g h (M:derives G(tables p a))(pol:rules G Q p a)
 (O:derives G(entry(pars p)d n t l g h))(A:derives G(active Q(pack p a)n t l)):derives G(good Q p n t l).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyInduction.run G Q(ArithmeticFusedOccurrenceCopyShiftActive.motive Q)6 p a d n t l g h);[get M|exact O| |exact A].
 intros K f b v s mv;cbn zeta;intros top tests data0 on;apply ArithmeticFusedOccurrenceCopyShiftLayer.unpack.
 pose proof(mv _ M) as mm;rewrite tables_ren in mm.
 exact (activated K Q(ren f p)(ren f a)b v s mm(ArithmeticFusedOccurrenceCopyShiftLayer.lift G Q p a K f mv pol)top data0 on).
Qed.
End ArithmeticFusedOccurrenceCopyShiftReconstruction.
Print Assumptions ArithmeticFusedOccurrenceCopyShiftReconstruction.run.
