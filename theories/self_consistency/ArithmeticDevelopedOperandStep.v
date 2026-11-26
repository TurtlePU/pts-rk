(** A real greedy pass on the operand changes the raw substituted classifier.
    Construct its new value and transport the original successful reading
    in the same fixed observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticParallelPassObservation ArithmeticGuardedSubstitutionSweep
 ArithmeticProjectedRawInput ArithmeticModelCarrier ArithmeticTermTowerBounds ArithmeticObservedPassScope ArithmeticDevelopedOperandRow
 ArithmeticDevelopedReadbackFixed ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentBinder ArithmeticDomainSyntax.
Module ArithmeticDevelopedOperandStep.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row Q:=(ArithmeticDevelopedOperandRow.row (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)).
Local Abbreviation cert Q:=(ArithmeticDevelopedReadbackFixed.cert (normal_bound Q)(normal_table Q)).
Local Abbreviation scope Q n x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Scope[n;x]).
Local Abbreviation subst0 Q:=(ArithmeticGuardedSubstitutionSweep.raw (syntax_bound Q)(syntax_table Q)).
Local Abbreviation room:=ArithmeticDevelopedReadbackFixed.room. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation actual:=ArithmeticParallelPassObservation.actual.
Local Abbreviation rawcap:=(ArithmeticTermTowerBounds.iterate 153).
Local Ltac lift m a law:=let h:=fresh in pose proof(m _ a) as h;rewrite law in h;exact h.
Definition value G Q q b n B x y t z u d X (mq:derives G(conditions Q))(fund:derives G(room Q X d))(fq:derives G(fr q))
 (source:sc G (Succ n)B)(sx:sc G n x)(sy:derives G(scope Q n y))(edge:derives G(actual q n x y))
 (old:derives G(subst0 Q B x t))(new:derives G(subst0 Q B y z))(rd:derives G(cert Q b n t d u))
 (bn:derives G(Le n X))(bz:derives G(Le z X))(bu:derives G(Le u X)):derives G(row Q b n B y d u X).
Proof.
 pose(mr:=original_model _ _ mq).
 eapply(ArithmeticGuardedSubstitutionSweep.supply_optional G q q (syntax_bound Q)(syntax_table Q)(syntax_bound Q)(syntax_table Q)n B B x y t z _ fq fq mr mr
 (or_left _ _ _ (eq_reflexivity _ _)) edge old new source sx).
 intros J f m W R H raw super pass;rewrite ArithmeticDevelopedOperandRow.row_ren.
 eapply(ArithmeticDevelopedOperandRow.pack _ _ _ _ _ _ _ _ _ (rn f z));[lift m sy fact_rename|exact(m _ bz)|lift m new ArithmeticGuardedSubstitutionSweep.raw_ren|].
 eapply(ArithmeticDevelopedReadbackFixed.across J (rename_parameters f Q)b W W R H (rn f n)(rn f t)(rn f z)(rn f u)(rn f X)(rn f d));
 [lift m mq conditions_rename|lift m fund ArithmeticDevelopedReadbackFixed.room_ren|exact raw|exact super|apply or_right;exact pass|
 exact(m _ bn)|exact(m _ bz)|exact(m _ bu)|lift m rd ArithmeticDevelopedReadbackFixed.cert_ren].
Qed.
Definition construct G Q q b n B x y t u d X E (mq:derives G(conditions Q))(fund:derives G(room Q X d))(fq:derives G(fr q))
 (source:sc G (Succ n)B)(sx:sc G n x)(sy:derives G(scope Q n y))(edge:derives G(actual q n x y))
 (old:derives G(subst0 Q B x t))(rd:derives G(cert Q b n t d u))
 (sn:derives G(Le n E))(sb:derives G(Le B E))(by0:derives G(Le y E))(bs:derives G(Le(rawcap E)(syntax_bound Q)))
 (bx:derives G(Le(rawcap E)X))(bn:derives G(Le n X))(bu:derives G(Le u X)):derives G(row Q b n B y d u X).
Proof.
 pose(mr:=original_model _ _ mq);assert(ys:sc G n y) by (exists (syntax_bound Q),(syntax_table Q);split;assumption).
 eapply(ArithmeticProjectedRawInput.observe G E n Zero y B _ ys source (zero G n) sn by0 sb);intros J f z m detail.
 rewrite ArithmeticDevelopedOperandRow.row_ren;destruct detail as [T mt rr _ bound].
 pose proof(m _ mq) as mq1;rewrite conditions_rename in mq1.
 pose proof(m _ bs) as bs1;cbn [rename_formula] in bs1;rewrite ArithmeticTermTowerBounds.iterate_rename in bs1.
 pose proof(m _ bx) as bx1;cbn [rename_formula] in bx1;rewrite ArithmeticTermTowerBounds.iterate_rename in bx1.
 pose(new:=ArithmeticModelCarrier.original_fact J _ _ _ _ _ _ bs1 mt (original_model _ _ mq1) rr).
 eapply(value J (rename_parameters f Q)(ren f q)b (rn f n)(rn f B)(rn f x)(rn f y)(rn f t)z(rn f u)(rn f d)(rn f X)mq1
 ltac:(lift m fund ArithmeticDevelopedReadbackFixed.room_ren)ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename)
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m source)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx)
 ltac:(lift m sy fact_rename)ltac:(lift m edge ArithmeticParallelPassObservation.actual_rename)
 ltac:(lift m old ArithmeticGuardedSubstitutionSweep.raw_ren)new ltac:(lift m rd ArithmeticDevelopedReadbackFixed.cert_ren)
 (m _ bn)(transitive _ _ _ _ bound bx1)(m _ bu)).
Qed.
Theorem step G Q q b n B x y u d X E (mq:derives G(conditions Q))(fund:derives G(room Q X d))(fq:derives G(fr q))
 (source:sc G (Succ n)B)(edge:derives G(actual q n x y))(old:derives G(row Q b n B x d u X))
 (sn:derives G(Le n E))(sb:derives G(Le B E))(by0:derives G(Le y E))(bs:derives G(Le(rawcap E)(syntax_bound Q)))
 (bx:derives G(Le(rawcap E)X))(bn:derives G(Le n X))(bu:derives G(Le u X))(scprice:derives G(Le(ArithmeticObservedPassScope.cost q)(syntax_bound Q))):
 derives G(row Q b n B y d u X).
Proof.
 eapply(ArithmeticDevelopedOperandRow.open_row _ _ _ _ _ _ _ _ _ _ _ _ _ old);intros J f t m scx _ sub rd;rewrite ArithmeticDevelopedOperandRow.row_ren.
 pose(Q1:=rename_parameters f Q);pose(q1:=ren f q);pose proof(m _ mq) as mm;rewrite conditions_rename in mm;pose(orig:=original_model _ _ mm).
 pose proof(m _ fq) as f1;rewrite ArithmeticParallelPassObservation.frame_rename in f1.
 pose proof(m _ edge) as e;rewrite ArithmeticParallelPassObservation.actual_rename in e.
 pose proof(m _ scprice) as room0;cbn [rename_formula] in room0;rewrite ArithmeticObservedPassScope.cost_ren in room0.
 pose(scy:=ArithmeticObservedPassScope.destination J q1 (syntax_bound Q1)(syntax_table Q1)(syntax_bound Q1)(syntax_table Q1)
 (rn f n)(rn f x)(rn f y)f1 (or_right _ _ _ e) orig scx orig room0).
 assert(sx:sc J (rn f n)(rn f x)) by (exists(syntax_bound Q1),(syntax_table Q1);split;assumption).
 eapply(construct J Q1 q1 b (rn f n)(rn f B)(rn f x)(rn f y)t(rn f u)(rn f d)(rn f X)(rn f E)mm
 ltac:(lift m fund ArithmeticDevelopedReadbackFixed.room_ren)f1 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m source)sx scy e sub rd
 (m _ sn)(m _ sb)(m _ by0));[pose proof(m _ bs) as h|pose proof(m _ bx) as h|exact(m _ bn)|exact(m _ bu)];
 cbn [rename_formula] in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
Qed.
End ArithmeticDevelopedOperandStep.
Print Assumptions ArithmeticDevelopedOperandStep.step.
