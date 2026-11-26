(** An occurrence's two original grades can survive any finite sequence
    of retained copies and sweeps. Each copy consumes the actual rank row
    and lexical guard at its input and the ordinary post row at its result. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticUniformLambdaView ArithmeticSourceModelWitnesses ArithmeticSelectedStampProgram
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceBinderAction ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticFusedOccurrenceCopySweepChain ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyRetained
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation rk:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation sel p m k t l g:=(ArithmeticSelectedStampProgram.selected (p 9)(guard p)m k t l g).
Local Abbreviation scope p n x:=(ArithmeticCheckerFacts.fact (p 3)(Succ(p 1)) Scope [n;x]).
Local Abbreviation side:=ArithmeticFusedOccurrenceCopySweepCode.side. Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation lang:=ArithmeticFusedOccurrenceCopyInterface.language. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Local Ltac fields:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Definition destination G p d n t l g h A b Z (P:derives G(models p))(R:derives G(row p d n t l g h))(E:derives G(Eq t(lam A b)))
 (go:forall K f i j,ext G K f->derives K(reading (pars(ren f p))(rn f n)(rn f t)(rn f l)i j)->derives K(rename_formula f Z)):derives G Z.
Proof.
 pose (R0:=ArithmeticUniformLambdaView.move _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity G _)(eq_reflexivity G _) E R).
 eapply (ArithmeticUniformLambdaView.observe G p d n A b l g h Z P R0).
 intros K f al bl ag bg dom ah bh mv V;apply (go K f dom bg mv).
 pose proof (mv _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose proof (mv _ R) as rt;rewrite ArithmeticUniformStampObservers.row_ren in rt.
 eapply (ArithmeticFusedOccurrenceCopyInterface.from_rows K (pars(ren f p))(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h)(rn f A)(rn f b)al bl dom bg ag ah bh);
 [exact eq|get V|get rt|eapply and_left;eapply and_left;eapply and_right;exact V|eapply and_left;eapply and_left;do 2 eapply and_right;exact V].
Defined.
Definition from_output G w p q box cap n x l g h N d A t cv i j al bl bh k depth m u a I J
 (W:derives G(model w))(P:derives G(models p))(Q:derives G(models q))(M:derives G(cm box))
 (old:derives G(ArithmeticRankedRedexCases.entry w cap N t bl j bh))(arg:derives G(row p d n x l g h))(sc:derives G(scope p n x))
 (cp:derives G(move box k x l (lam A t)(bind cv i al bl)u a))(sel0:derives G(sel p depth k (lam A t)(bind cv i al bl)g))
 (out:derives G(reading(pars q)m u a I J)):derives G(reading(pars q)m u a i j).
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch lang G true (pars q) u a m I J);[exact out|].
 intros K f s mv bounds record;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose proof (mv _ P) as pp;rewrite ArithmeticUniformStampObservers.models_ren in pp.
 pose proof (mv _ Q) as qq;rewrite ArithmeticUniformStampObservers.models_ren in qq.
 pose proof (mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm.
 pose proof (mv _ old) as oo;unfold ArithmeticRankedRedexCases.entry in oo;rewrite ArithmeticRankedRedexProgram.fact_rename in oo.
 pose proof (mv _ arg) as aa;rewrite ArithmeticUniformStampObservers.row_ren in aa.
 pose proof (mv _ sc) as ss;rewrite ArithmeticCheckerFacts.fact_rename in ss.
 pose proof (mv _ cp) as cp0;rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticBinaryConstructors.binary_rename in cp0;unfold bind in cp0;rewrite !ArithmeticCallSyntax.pair_rename in cp0.
 pose proof (mv _ sel0) as sx;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren,ArithmeticBinaryConstructors.binary_rename in sx;unfold bind in sx;rewrite !ArithmeticCallSyntax.pair_rename in sx.
 pose (v:=ArithmeticFusedOccurrenceCopyRetained.from_entry K (ren f w)(ren f p)(ren f q)(ren f box)
 (rn f cap)(rn f d)(rn f n)(rn f x)(rn f l)(rn f g)(rn f h)(rn f N)(rn f A)(rn f t)(rn f cv)(rn f i)(rn f j)(rn f al)(rn f bl)(rn f bh)(rn f k)(rn f depth)(rn f m)(rn f u)(rn f a)(rn f I)(rn f J)s 0
 (ArithmeticRankedOccurrenceInduction.lift_model G w K f mv W) pp qq mm oo aa ss cp0 sx record).
 eapply (ArithmeticFusedOccurrenceCopyInterface.pack K (pars(ren f q)) _ _ _ _ _ s 0).
 - intros z B;apply bounds;cbn;replace (z+0) with z by lia;exact B.
 - eapply ArithmeticFusedOccurrenceCopyInterface.change;[apply symmetry;get v|apply symmetry;get v|exact record].
Qed.
Local Ltac lift_fact mv H:=let u:=fresh in pose proof (mv _ H) as u;
 repeat first[rewrite ArithmeticUniformStampObservers.models_ren in u|rewrite ArithmeticUniformStampObservers.row_ren in u|
 rewrite ArithmeticOccurrenceCopyDescent.models_ren in u|rewrite ArithmeticOccurrenceCopyDescent.move_ren in u|
 rewrite ArithmeticSelectedStampProgram.selected_rename in u|rewrite ArithmeticUniformStampObservers.guard_ren in u|
 rewrite ArithmeticCheckerFacts.fact_rename in u|rewrite ArithmeticBinaryConstructors.binary_rename in u|
 rewrite ArithmeticCallSyntax.pair_rename in u|progress unfold bind in u|rewrite ArithmeticRankedRedexProgram.fact_rename in u|
 progress unfold ArithmeticRankedRedexCases.entry in u];exact u.
Definition at_shape G w p q box cap n x l g h N d A t cv i j al bl bh k depth m u a e out rootFlag B v
 (W:derives G(model w))(P:derives G(models p))(Q:derives G(models q))(M:derives G(cm box))
 (old:derives G(ArithmeticRankedRedexCases.entry w cap N t bl j bh))(arg:derives G(row p d n x l g h))(sc:derives G(scope p n x))
 (cp:derives G(move box k x l (lam A t)(bind cv i al bl)u a))(sel0:derives G(sel p depth k (lam A t)(bind cv i al bl)g))
 (target:derives G(row q e m u a out rootFlag))(raw:derives G(Eq u(lam B v))):derives G(reading(pars q)m u a i j).
Proof.
 eapply (destination G q e m u a out rootFlag B v _ Q target raw);intros K f I J mv record;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 eapply (from_output K (ren f w)(ren f p)(ren f q)(ren f box)(rn f cap)(rn f n)(rn f x)(rn f l)(rn f g)(rn f h)(rn f N)(rn f d)
 (rn f A)(rn f t)(rn f cv)(rn f i)(rn f j)(rn f al)(rn f bl)(rn f bh)(rn f k)(rn f depth)(rn f m)(rn f u)(rn f a)I J);
 [exact (ArithmeticRankedOccurrenceInduction.lift_model G w K f mv W)|lift_fact mv P|lift_fact mv Q|lift_fact mv M|
 lift_fact mv old|lift_fact mv arg|lift_fact mv sc|lift_fact mv cp|lift_fact mv sel0|exact record].
Qed.
Definition literal G w p q box cap n x l g h N d A t cv i j al bl bh k depth m u a e out rootFlag
 (W:derives G(model w))(P:derives G(models p))(Q:derives G(models q))(M:derives G(cm box))
 (old:derives G(ArithmeticRankedRedexCases.entry w cap N t bl j bh))(arg:derives G(row p d n x l g h))(sc:derives G(scope p n x))
 (cp:derives G(move box k x l (lam A t)(bind cv i al bl)u a))(sel0:derives G(sel p depth k (lam A t)(bind cv i al bl)g))
 (target:derives G(row q e m u a out rootFlag)):derives G(reading(pars q)m u a i j).
Proof.
 eapply (ArithmeticOccurrenceBinderAction.children G box k x l A t al bl cv i u a);[exact M|exact cp|].
 intros K f B v ls rs shifted mv raw labels actions;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 eapply (at_shape K (ren f w)(ren f p)(ren f q)(ren f box)(rn f cap)(rn f n)(rn f x)(rn f l)(rn f g)(rn f h)(rn f N)(rn f d)
 (rn f A)(rn f t)(rn f cv)(rn f i)(rn f j)(rn f al)(rn f bl)(rn f bh)(rn f k)(rn f depth)(rn f m)(rn f u)(rn f a)(rn f e)(rn f out)(rn f rootFlag) B v);
 [exact (ArithmeticRankedOccurrenceInduction.lift_model G w K f mv W)|lift_fact mv P|lift_fact mv Q|lift_fact mv M|
 lift_fact mv old|lift_fact mv arg|lift_fact mv sc|lift_fact mv cp|lift_fact mv sel0|lift_fact mv target|exact raw].
Qed.
Theorem copy G w p q box n x l g h N d t b i j k depth m u a e out hf
 (W:derives G(model w))(P:derives G(models p))(Q:derives G(models q))(M:derives G(cm box))
 (old:derives G(reading w N t b i j))(arg:derives G(row p d n x l g h))(sc:derives G(scope p n x))
 (action:derives G(move box k x l t b u a))(selected:derives G(sel p depth k t b g))(target:derives G(row q e m u a out hf)):
 derives G(reading(pars q)m u a i j).
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch lang G true w t b N i j);[exact old|].
 intros K f s mv bounds prev;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose (er:=and_left _ _ _ prev);pose (el:=and_left _ _ _ (and_right _ _ _ prev)).
 pose proof (mv _ action) as act;rewrite ArithmeticOccurrenceCopyDescent.move_ren in act.
 pose proof (mv _ selected) as sel0;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in sel0.
 assert (cp:derives K(move (ren f box)(rn f k)(rn f x)(rn f l)(lam(s 0)(s 1))(bind(s 2)(rn f i)(s 3)(s 4))(rn f u)(rn f a))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact act]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact act]];repeat first[split|apply eq_reflexivity|exact tt|exact er|exact el]. }
 eapply (literal K (ren f w)(ren f p)(ren f q)(ren f box)(s 5)(rn f n)(rn f x)(rn f l)(rn f g)(rn f h)(Succ(rn f N))(rn f d)
 (s 0)(s 1)(s 2)(rn f i)(rn f j)(s 3)(s 4)(s 6)(rn f k)(rn f depth)(rn f m)(rn f u)(rn f a)(rn f e)(rn f out)(rn f hf));
 [exact (ArithmeticRankedOccurrenceInduction.lift_model G w K f mv W)|lift_fact mv P|lift_fact mv Q|lift_fact mv M|get prev|
 lift_fact mv arg|lift_fact mv sc|exact cp| |lift_fact mv target].
 eapply ArithmeticFactTransport.transport;[|exact sel0];repeat first[split|apply eq_reflexivity|exact tt|exact er|exact el].
Qed.
End ArithmeticFusedOccurrenceCopyTransport.
Print Assumptions ArithmeticFusedOccurrenceCopyTransport.copy.
