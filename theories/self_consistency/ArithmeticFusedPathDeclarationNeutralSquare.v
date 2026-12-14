(** The neutral read branch supplies the normalized operand. The original
    application supplies its literal [a]B and read to T. Only the hidden
    codomain's substituted read must be recovered separately. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets
 ArithmeticCapturedBinderRows ArithmeticCapturedInnerReadCases ArithmeticProjectedRawInput ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationClassifier ArithmeticFusedPathDeclarationSquare ArithmeticFusedPathDeclarationSquareRows
 ArithmeticNeutralClassifierReadback ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint.
Module ArithmeticFusedPathDeclarationNeutralSquare.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation raw W R op xs:=(fact R(Succ W)op xs). Local Abbreviation orig W R:=(model W R(Succ W)).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation fields:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation ret:=ArithmeticCapturedInnerReadCases.result.
Local Abbreviation witness:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation receipt Z:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound Z)(syntax_table Z)(normal_bound Z)(normal_table Z)).
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac lift m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Definition wmove G op xs J f (m:mv G J f)(old:witness G op xs):witness J op(map(rn f)xs).
Proof. destruct old as [W [R [mt st]]];exists(rn f W),(rn f R);split;[lift m mt model_rename|lift m st fact_rename]. Defined.
Definition line G Q op xs (m:derives G(conditions Q))(r:derives G(raw(syntax_bound Q)(syntax_table Q)op xs)):witness G op xs.
Proof. exists(syntax_bound Q),(syntax_table Q);split;[exact(original_model _ _ m)|exact r]. Defined.
Definition fresh G Q Z PB q n k u a B x h T rawT scriptT z len L ar na ha br nb hb ur X
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mb:derives G(conditions PB))(fq:derives G(fr q))(dep:derives G(Le k n))
 (sb:sc G(Succ(Succ n))B)(sa:sc G(Succ n)a)(su:sc G n u)
 (old:derives G(raw(syntax_bound Q)(syntax_table Q)Substitute[Zero;a;B;x]))(rd:derives G(read Q(Succ n)x h T))
 (op:derives G(row Q n k u T rawT scriptT z))(walk:derives G(hist(q 0)(q 5)n rawT z len L))(nz:derives G(nf Z n z))
 (argument:derives G(raw(syntax_bound Q)(syntax_table Q)Substitute[k;u;a;ar]))(ra:derives G(read Q n ar ha na))
 (shift:witness G Shift[Zero;u;ur])(cod:witness G Substitute[Succ k;ur;B;br])(rb:derives G(read PB(Succ n)br hb nb))
 (go:forall J f Y,mv G J f->derives J(conditions Y)->derives J(receipt Y(rn f n)(rn f na)(rn f nb)(rn f z))->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(ArithmeticFusedPathDeclarationClassifier.actual G Q Z q n k u x h T rawT scriptT z len L X mq mz fq dep su rd op walk nz).
 intros J f W R total PC d m mt ss mc rc.
 pose(mb1:=m _ mb). rewrite conditions_rename in mb1. pose(mq1:=m _ mq). rewrite conditions_rename in mq1.
 pose(rargs:=m _ ra). rewrite ArithmeticTypedSourcePackets.read_rename in rargs. pose(rbody:=m _ rb). rewrite ArithmeticTypedSourcePackets.read_rename in rbody.
 assert(reads:derives J(ArithmeticFusedPathDeclarationSquare.readings(rename_parameters f PB)(rename_parameters f Q)PC(rn f n)(rn f br)(rn f nb)(rn f hb)(rn f ar)(rn f na)(rn f ha)total(rn f z)d)).
 {unfold ArithmeticFusedPathDeclarationSquare.readings;repeat first [assumption|apply and_intro]. }
 assert(add0:witness J Substitute[rn f k;rn f u;rn f x;total])by(exists W,R;split;assumption).
 eapply (ArithmeticFusedPathDeclarationSquareRows.collect J(rn f n)(rn f k)(rn f u)(rn f a)(rn f B)(rn f x)(rn f ar)(rn f br)(rn f ur)total _ (m _ dep)
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su)
 (wmove _ _ _ _ _ m(line _ _ _ _ mq old))add0 (wmove _ _ _ _ _ m shift)(wmove _ _ _ _ _ m cod)(wmove _ _ _ _ _ m(line _ _ _ _ mq argument))).
 intros K g V S m1 rows;pose proof(m1 _ reads)as r1;rewrite ArithmeticFusedPathDeclarationSquare.readings_ren in r1.
 eapply ArithmeticFusedPathDeclarationSquare.fresh;[exact rows|exact r1|]. intros M l Y m2 my result.
 rewrite !ArithmeticDomainSyntax.rename_formula_comp. repeat rewrite rename_term_comp in result.
 exact(go M _ Y(join _ _ _ _ _ (join _ _ _ _ _ m m1)m2)my result).
Qed.
Theorem at_read G Q Z PB q j n C k u t a T A B c cv d dv x hc ha rawT scriptT z len L fr0 ar script final v br nb hb ur X
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mb:derives G(conditions PB))(fq:derives G(fr q))(dep:derives G(Le k n))
 (sb:sc G(Succ(Succ n))B)(sa:sc G(Succ n)a)(su:sc G n u)
 (parts:derives G(fields Q j(Succ n)C t a T A B c cv d dv x hc ha))
 (op:derives G(row Q n k u T rawT scriptT z))(walk:derives G(hist(q 0)(q 5)n rawT z len L))(nz:derives G(nf Z n z))
 (argument:derives G(raw(syntax_bound Q)(syntax_table Q)Substitute[k;u;a;ar]))
 (seen:derives G(ret ArithmeticCapturedInnerReadCases.Neutral Q n fr0 ar script final v))
 (shift:witness G Shift[Zero;u;ur])(cod:witness G Substitute[Succ k;ur;B;br])(rb:derives G(read PB(Succ n)br hb nb))
 (go:forall J f Y,mv G J f->derives J(conditions Y)->derives J(receipt Y(rn f n)(rn f(v 4))(rn f nb)(rn f z))->derives J(rename_formula f X)):derives G X.
Proof. eapply(fresh G Q Z PB q n k u a B x hc T rawT scriptT z len L ar(v 4)(v 1)br nb hb ur X);
 [exact mq|exact mz|exact mb|exact fq|exact dep|exact sb|exact sa|exact su|field parts|field parts|exact op|exact walk|exact nz|exact argument|field seen|exact shift|exact cod|exact rb|exact go]. Qed.
End ArithmeticFusedPathDeclarationNeutralSquare.
Print Assumptions ArithmeticFusedPathDeclarationNeutralSquare.at_read.
