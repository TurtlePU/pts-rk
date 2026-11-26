(** The original application classifier reads [a]B to T. Transport this
    counted prefix through a deletion and append the physical history of
    the substituted T. This derives the third read of the dependent
    application square in a newly constructed checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets
 ArithmeticFusedPathDeclarationReadCut ArithmeticDevelopedClassifierPrefix ArithmeticCapturedBinderRows ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticFusedZeroSelection ArithmeticProjectedRawInput ArithmeticNeutralRawResult
 ArithmeticReadbackScopeBounds ArithmeticTermTowerBounds.
Module ArithmeticFusedPathDeclarationClassifier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation orig W R:=(model W R(Succ W)).
Local Abbreviation sub W R k u t x:=(fact R(Succ W)Substitute[k;u;t;x]). Local Abbreviation scopeBound:=ArithmeticReadbackScopeBounds.limit.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Definition offer G n k u t z X:=forall J f W R total P d,mv G J f->derives J(orig W R)->derives J(sub W R(rn f k)(rn f u)(rn f t)total)->
 derives J(conditions P)->derives J(read P(rn f n)total d(rn f z))->derives J(rename_formula f X).
Definition carry G n k u t z X J f (m:mv G J f)(go:offer G n k u t z X):offer J(rn f n)(rn f k)(rn f u)(rn f t)(rn f z)(rename_formula f X).
Proof. intros K l W R total P d more mr ss mm rr;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in ss;repeat rewrite rename_term_comp in rr.
 exact(go K _ W R total P d(join _ _ _ _ _ m more)mr ss mm rr). Qed.
Local Ltac lift m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;exact v.
Definition observed G Q Z q n k u t h T y s z rounds L W R total X
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mf:derives G(fr q))(depth:derives G(Le k n))(su:sc G n u)
 (source:derives G(read Q(Succ n)t h T))(op:derives G(row Q n k u T y s z))(walk:derives G(hist(q 0)(q 5)n y z rounds L))
 (end0:derives G(nf Z n z))(mt:derives G(orig W R))(st:derives G(sub W R k u t total))(scoped:sc G n total)(go:offer G n k u t z X):derives G X.
Proof.
 eapply (ArithmeticFusedPathDeclarationReadCut.named G Q n k u t h T W R(syntax_bound Q)(syntax_table Q)total y X mq depth source su mt st(original_model _ _ mq)(and_left _ _ _ op)).
 intros J f A B C D R0 N H S i m models limit path.
 eapply (ArithmeticDevelopedClassifierPrefix.through J(rename_parameters f Z)(ren f q)(rn f n)(rn f total)i(rn f y)(rn f z)(rn f rounds)(rn f L)A B C D R0 N H S);
 [lift m mz conditions_rename|lift m mf ArithmeticParallelPassObservation.frame_rename|lift m end0 ArithmeticHereditaryNormalSyntax.normal_rename|
 exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scoped)|exact models|exact path|lift m walk ArithmeticNormalHistorySyntax.history_rename|].
 intros K g P cert more chk rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rd.
 pose(merged:=join _ _ _ _ _ m more).
 exact(go K _ (rn (fun i=>g(f i))W)(rn (fun i=>g(f i))R)(rn (fun i=>g(f i))total)P cert merged
 ltac:(lift merged mt model_rename)ltac:(lift merged st fact_rename)chk rd).
Qed.
Definition at_scope G Q Z q n k u t h T y s z rounds L X
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mf:derives G(fr q))(depth:derives G(Le k n))(su:sc G n u)(st:sc G(Succ n)t)
 (source:derives G(read Q(Succ n)t h T))(op:derives G(row Q n k u T y s z))(walk:derives G(hist(q 0)(q 5)n y z rounds L))
 (end0:derives G(nf Z n z))(go:offer G n k u t z X):derives G X.
Proof.
 pose(W:=sum[n;u;t]). eapply (ArithmeticProjectedRawInput.observe G W n k u t X su st depth);
 [unfold W;ArithmeticFusedZeroSelection.pick|unfold W;ArithmeticFusedZeroSelection.pick|unfold W;ArithmeticFusedZeroSelection.pick|].
 intros J f total m [R model0 raw0 scope0 bound].
 eapply (observed J(rename_parameters f Q)(rename_parameters f Z)(ren f q)(rn f n)(rn f k)(rn f u)(rn f t)(rn f h)(rn f T)(rn f y)(rn f s)(rn f z)(rn f rounds)(rn f L)_ R total).
 - lift m mq conditions_rename.
 - lift m mz conditions_rename.
 - lift m mf ArithmeticParallelPassObservation.frame_rename.
 - exact(m _ depth).
 - exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su).
 - lift m source ArithmeticTypedSourcePackets.read_rename.
 - lift m op ArithmeticCapturedBinderRows.row_ren.
 - lift m walk ArithmeticNormalHistorySyntax.history_rename.
 - lift m end0 ArithmeticHereditaryNormalSyntax.normal_rename.
 - exact model0.
 - exact raw0.
 - exact scope0.
 - exact(carry _ _ _ _ _ _ _ _ _ m go).
Qed.
Theorem actual G Q Z q n k u t h T y s z rounds L X
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mf:derives G(fr q))(depth:derives G(Le k n))(su:sc G n u)
 (source:derives G(read Q(Succ n)t h T))(op:derives G(row Q n k u T y s z))(walk:derives G(hist(q 0)(q 5)n y z rounds L))
 (end0:derives G(nf Z n z))(go:offer G n k u t z X):derives G X.
Proof.
 eapply(ArithmeticProjectedRawInput.fresh G(scopeBound(syntax_bound Q)(normal_bound Q))X);intros J f R m mr;rewrite ArithmeticReadbackScopeBounds.limit_rename in mr.
 pose proof(m _ mq)as mm;rewrite conditions_rename in mm. pose proof(m _ source)as rr;rewrite ArithmeticTypedSourcePackets.read_rename in rr.
 pose(st:=ArithmeticNeutralRawResult.read_scoped J(rename_parameters f Q)(Succ(rn f n))(rn f t)(rn f h)(rn f T)_ R mm mr(reflexive _ _)rr).
 eapply (at_scope J(rename_parameters f Q)(rename_parameters f Z)(ren f q)(rn f n)(rn f k)(rn f u)(rn f t)(rn f h)(rn f T)(rn f y)(rn f s)(rn f z)(rn f rounds)(rn f L)).
 - exact mm.
 - lift m mz conditions_rename.
 - lift m mf ArithmeticParallelPassObservation.frame_rename.
 - exact(m _ depth).
 - exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su).
 - exact st.
 - exact rr.
 - lift m op ArithmeticCapturedBinderRows.row_ren.
 - lift m walk ArithmeticNormalHistorySyntax.history_rename.
 - lift m end0 ArithmeticHereditaryNormalSyntax.normal_rename.
 - exact(carry _ _ _ _ _ _ _ _ _ m go).
Qed.
End ArithmeticFusedPathDeclarationClassifier.
Print Assumptions ArithmeticFusedPathDeclarationClassifier.actual.
