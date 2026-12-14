(** The classifier [k]u ([a]B) reads to the physical classifier endpoint
    in syntax and normal tables of height at most 1100 over the caller's
    data. The designated output checker is used solely for normality. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets
 ArithmeticFusedPathDeclarationPrefixPrice ArithmeticDevelopedClassifierPrefix ArithmeticCapturedBinderRows ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation
 ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticTermTowerBounds
 ArithmeticSeededGreedyReadback ArithmeticSeededReadbackPrice ArithmeticConstructedStandardReadbackSyntax ArithmeticNeutralSquarePrice ArithmeticNeutralTraceReadback
 ArithmeticGreedyBoundedEndpoint ArithmeticGreedyLocalPrice ArithmeticTypedModelSyntax ArithmeticFusedZeroBinderPrice ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticReadbackScopeBounds ArithmeticNeutralRawResult.
Module ArithmeticFusedPathDeclarationClassifierPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation orig W R:=(model W R(Succ W)).
Local Abbreviation sub W R k u t x:=(fact R(Succ W)Substitute[k;u;t;x]). Local Abbreviation tiny:=ArithmeticGreedyBoundedEndpoint.seed.
Local Abbreviation inst:=ArithmeticTypedModelSyntax.instance. Local Abbreviation paid:=ArithmeticNeutralSquarePrice.paid. Local Abbreviation fields:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package. Local Abbreviation start:=ArithmeticSeededGreedyReadback.start.
Local Abbreviation obs:=ArithmeticDevelopedClassifierPrefix.observers. Local Abbreviation one:=ArithmeticFusedZeroBinderPrice.one.
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Local Ltac grow h:=eapply transitive;[exact h|apply height_monotone;lia].
Local Ltac base h:=eapply transitive;[exact h|apply increasing].
Local Opaque iterate.
Definition bill q v n total h z rounds:=let P:=inst(tiny n z)Zero Zero Zero Zero in
 ArithmeticSeededGreedyReadback.budget q(iterate 640 v)(syntax_bound P)(normal_bound P)n total h rounds.
Lemma bill_ren q v n total h z rounds f:rn f(bill q v n total h z rounds)=bill(ren f q)(rn f v)(rn f n)(rn f total)(rn f h)(rn f z)(rn f rounds).
Proof. unfold bill;rewrite ArithmeticSeededGreedyReadback.budget_ren,iterate_rename;cbn [syntax_bound normal_bound inst];
 rewrite ArithmeticTypedModelSyntax.syntax_limit_rename,ArithmeticTypedModelSyntax.normal_limit_rename,ArithmeticGreedyBoundedEndpoint.seed_ren;reflexivity. Qed.
Lemma fields_ren q r v f:rename_formula f(fields q r v)=fields(ren f q)(rn f r)(rn f v).
Proof. unfold fields;cbn [rename_formula];rewrite iterate_rename;reflexivity. Qed.
Definition price G q v n total h z r
 (f:derives G(fields q r v))(nn:derives G(Le n v))(zz:derives G(Le z(iterate 301 v)))(tt:derives G(Le total(iterate 153 v)))(hh:derives G(Le h v)):
 derives G(paid(bill q v n total h z r)(iterate 1100 v)).
Proof.
 assert(b:derives G(Le(tiny n z)(iterate 386 v)))by(rewrite(iterate_add 85 301);apply(ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticGreedyLocalPrice.seed_sub ArithmeticGreedyLocalPrice.seed_height);[base nn|exact zz]).
 pose proof(ArithmeticSourceModelWitnesses.carriers _ _ _ b)as cc;rewrite <-(iterate_add 256 386)in cc.
 assert(cost:derives G(Le(bill q v n total h z r)(iterate 958 v))).
 {rewrite(iterate_add 308 650);apply ArithmeticSeededReadbackPrice.limit;intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];cbn [nth];
 first [field f|solve[apply height_monotone;lia]|solve[grow(and_left _ _ _ cc)]|solve[grow(and_right _ _ _ cc)]|solve[base nn]|solve[grow tt]|solve[base hh]|destruct i;apply zero]. }
 apply and_intro.
 - eapply transitive with(t:=iterate(58+958)v);[rewrite iterate_add;apply(one _ _ ArithmeticConstructedStandardReadbackSyntax.syntax_bound_subst ArithmeticGreedyLocalPrice.syntax_height);exact cost|apply height_monotone;lia].
 - eapply transitive with(t:=iterate(132+958)v);[rewrite iterate_add;apply(one _ _ ArithmeticConstructedStandardReadbackSyntax.normal_bound_subst ArithmeticGreedyLocalPrice.normal_height);exact cost|apply height_monotone;lia].
Qed.
Definition after G Z q v n total i h y z r L R N H S (mz:derives G(conditions Z))(mf:derives G(fr q))(end0:derives G(nf Z n z))
 (seed:derives G(start(obs(iterate 640 v)R N H S)n total i y))(bound:derives G(Le i h))(walk:derives G(hist(q 0)(q 5)n y z r L)):
 derives G(pkg(bill q v n total h z r)n total z).
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(tiny n z));intros J f A B C D m _ _ _ _ mm;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,bill_ren.
 rewrite ArithmeticGreedyBoundedEndpoint.seed_ren in mm. pose(P:=inst(tiny(rn f n)(rn f z))A B C D).
 pose proof(m _ seed)as sr;rewrite ArithmeticSeededGreedyReadback.start_ren in sr.
 assert(run:derives J(start(obs(iterate 640(rn f v))(rn f R)(rn f N)(rn f H)(rn f S))(rn f n)(rn f total)(rn f i)(rn f y))).
 {rewrite <-iterate_rename;exact sr. }
 eapply(ArithmeticSeededGreedyReadback.from_trace J(ren f q)(obs(iterate 640(rn f v))(rn f R)(rn f N)(rn f H)(rn f S))(syntax_bound P)A(normal_bound P)B
 (rn f n)(rn f total)(rn f i)(rn f y)(rn f z)(rn f r)(rn f L)(rn f h)).
 - exact(m _ bound).
 - take m mf ArithmeticParallelPassObservation.frame_rename.
 - exact run.
 - exact(original_model _ _ mm).
 - exact(normal_model _ _ mm).
 - take m walk ArithmeticNormalHistorySyntax.history_rename.
 - eapply(ArithmeticGreedyBoundedEndpoint.recover _ (rename_parameters f Z));[take m mz conditions_rename|take m end0 ArithmeticHereditaryNormalSyntax.normal_rename|exact mm].
Qed.
Definition offer G v n k u t z X:=forall J f R total bill0,mv G J f->derives J(orig(iterate 153(rn f v))R)->
 derives J(sub(iterate 153(rn f v))R(rn f k)(rn f u)(rn f t)total)->derives J(pkg bill0(rn f n)total(rn f z))->
 derives J(paid bill0(iterate 1100(rn f v)))->derives J(rename_formula f X).
Definition carry G v n k u t z X J f (m:mv G J f)(go:offer G v n k u t z X):offer J(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)(rn f z)(rename_formula f X).
Proof. intros K l R total b m1 mr ss pack room;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in ss;repeat rewrite rename_term_comp in mr;repeat rewrite rename_term_comp in room;repeat rewrite rename_term_comp in pack.
 exact(go K _ R total b(join _ _ _ _ _ m m1)mr ss pack room). Qed.
Definition at_scope G Q Z q v n k u t h T y s z r L X (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mf:derives G(fr q))
 (cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))(ff:derives G(fields q r v))(cut:derives G(Le k n))(su:sc G n u)(st:sc G(Succ n)t)
 (source:derives G(read Q(Succ n)t h T))(op:derives G(row Q n k u T y s z))(walk:derives G(hist(q 0)(q 5)n y z r L))(end0:derives G(nf Z n z))
 (go:offer G v n k u t z X):derives G X.
Proof.
 pose(rf:=ArithmeticSourceSubstitutionReadbackPrice.read_field G Q(Succ n)t h T).
 assert(nn:derives G(Le n v))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(rf 0 source)|exact cn]).
 assert(tt:derives G(Le t v))by(exact(transitive _ _ _ _ (rf 1 source)cn)).
 assert(hh:derives G(Le h v))by(exact(transitive _ _ _ _ (rf 2 source)cn)).
 assert(uu:derives G(Le u v))by(eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ Substitute[k;u;T;y]1(and_left _ _ _ op))|exact cs]).
 assert(zz:derives G(Le z v))by(eapply transitive;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ op))|exact cn]).
 eapply(ArithmeticProjectedRawInput.observe G v n k u t X su st cut nn uu tt);intros J f total m [R model0 sub0 scoped0 total_size].
 pose proof(m _ source)as rs;rewrite ArithmeticTypedSourcePackets.read_rename in rs. pose proof(m _ op)as rs1;rewrite ArithmeticCapturedBinderRows.row_ren in rs1.
 pose proof(m _ mq)as mm;rewrite conditions_rename in mm. pose(l:=rename_parameters f Q).
 eapply(ArithmeticFusedPathDeclarationPrefixPrice.bounded J l(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)(rn f h)(rn f T)(iterate 153(rn f v))R(syntax_bound l)(syntax_table l)total(rn f y)).
 - exact mm.
 - exact(m _ cs).
 - exact(m _ cn).
 - exact(m _ cut).
 - exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su).
 - exact(m _ nn).
 - exact(m _ uu).
 - exact rs.
 - exact model0.
 - exact sub0.
 - exact(original_model _ _ mm).
 - exact(and_left _ _ _ rs1).
 - exact scoped0.
 - exact total_size.
 - intros K g R0 N H S i m1 limit seed. pose(mg:=join _ _ _ _ _ m m1). pose(a:=fun i=>g(f i)).
   repeat rewrite rename_term_comp in seed;repeat rewrite rename_term_comp in limit. rewrite ArithmeticDomainSyntax.rename_formula_comp.
   eapply(go K a(rn g R)(rn g total)(bill(ren a q)(rn a v)(rn a n)(rn g total)(rn a h)(rn a z)(rn a r))mg).
   + pose proof(m1 _ model0)as mt;rewrite model_rename in mt;cbn [rename_term] in mt;rewrite iterate_rename,rename_term_comp in mt;exact mt.
   + pose proof(m1 _ sub0)as ss;rewrite fact_rename in ss;cbn [map rename_term]in ss;rewrite iterate_rename,!rename_term_comp in ss;exact ss.
   + eapply (after _ (rename_parameters a Z));[take mg mz conditions_rename|take mg mf ArithmeticParallelPassObservation.frame_rename|
     take mg end0 ArithmeticHereditaryNormalSyntax.normal_rename|exact seed|exact limit|take mg walk ArithmeticNormalHistorySyntax.history_rename].
   + eapply price;[take mg ff fields_ren|exact(mg _ nn)|base(mg _ zz)|pose proof(m1 _ total_size)as ts;cbn [rename_formula]in ts;rewrite iterate_rename,rename_term_comp in ts;exact ts|exact(mg _ hh)].
Qed.
Theorem actual G Q Z q v n k u t h T y s z r L X (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mf:derives G(fr q))
 (cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))(ff:derives G(fields q r v))(cut:derives G(Le k n))(su:sc G n u)
 (source:derives G(read Q(Succ n)t h T))(op:derives G(row Q n k u T y s z))(walk:derives G(hist(q 0)(q 5)n y z r L))(end0:derives G(nf Z n z))
 (go:offer G v n k u t z X):derives G X.
Proof.
 eapply(ArithmeticProjectedRawInput.fresh G(ArithmeticReadbackScopeBounds.limit(syntax_bound Q)(normal_bound Q))X);intros J f R m mr;rewrite ArithmeticReadbackScopeBounds.limit_rename in mr.
 pose proof(m _ mq)as mm;rewrite conditions_rename in mm. pose proof(m _ source)as rr;rewrite ArithmeticTypedSourcePackets.read_rename in rr.
 pose(st:=ArithmeticNeutralRawResult.read_scoped J(rename_parameters f Q)(Succ(rn f n))(rn f t)(rn f h)(rn f T)_ R mm mr(reflexive _ _)rr).
 eapply (at_scope J(rename_parameters f Q)(rename_parameters f Z)(ren f q)(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)(rn f h)(rn f T)(rn f y)(rn f s)(rn f z)(rn f r)(rn f L)).
 - exact mm.
 - take m mz conditions_rename.
 - take m mf ArithmeticParallelPassObservation.frame_rename.
 - exact(m _ cs).
 - exact(m _ cn).
 - take m ff fields_ren.
 - exact(m _ cut).
 - exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su).
 - exact st.
 - exact rr.
 - take m op ArithmeticCapturedBinderRows.row_ren.
 - take m walk ArithmeticNormalHistorySyntax.history_rename.
 - take m end0 ArithmeticHereditaryNormalSyntax.normal_rename.
 - exact(carry _ _ _ _ _ _ _ _ _ _ m go).
Qed.
End ArithmeticFusedPathDeclarationClassifierPrice.
Print Assumptions ArithmeticFusedPathDeclarationClassifierPrice.actual.
