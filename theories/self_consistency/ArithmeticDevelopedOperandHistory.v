(** Evaluate the same open classifier on every digit of a real operand
    history. A fixed table stores the substitutions and bounded readings;
    the superdevelopment relating successive values is proved locally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticRankedOccurrenceInduction ArithmeticRankedHistoryAtDigit
 ArithmeticRankedHistoryDescent ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticParallelPassObservation ArithmeticObservedPassScope ArithmeticProjectedRawInput ArithmeticModelCarrier ArithmeticTermTowerBounds
 ArithmeticDevelopedReadbackSupply ArithmeticDevelopedReadbackFixed ArithmeticDevelopedOperandRow ArithmeticDevelopedOperandStep
 ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticFusedZeroSelection ArithmeticReadbackRecoveryBounds ArithmeticGuardedSubstitutionSweep.
Module ArithmeticDevelopedOperandHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation read:=ArithmeticDevelopedReadbackSupply.reading.
Local Abbreviation row:=ArithmeticDevelopedOperandRow.row. Local Abbreviation room:=ArithmeticDevelopedReadbackFixed.room. Local Abbreviation rawcap:=(ArithmeticTermTowerBounds.iterate 153).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation cost:=ArithmeticObservedPassScope.cost. Local Ltac lift m a law:=let h:=fresh in pose proof(m _ a) as h;rewrite law in h;exact h.
Definition physical (b:bool):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive (fun p _ n x _ _ _=>row(p 6)(p 7)(p 8)(p 9)b n(p 10)x(p 11)(p 12)(p 13)) _ _ _ _).
 - intros;apply ArithmeticDevelopedOperandRow.row_bounded.
 - intros;rewrite (H 6),(H 7),(H 8),(H 9),(H 10),(H 11),(H 12),(H 13);reflexivity.
 - intros;apply ArithmeticDevelopedOperandRow.row_ren.
 - intros;apply ArithmeticDevelopedOperandRow.row_sub.
Defined.
Definition fields (q:nat->term) n L len v Q B d u X (i:nat):=match i with
 |0=>q 0|1=>q 5|2=>n|3=>L|4=>len|5=>v|6=>syntax_bound Q|7=>syntax_table Q|8=>normal_bound Q|9=>normal_table Q|10=>B|11=>d|12=>u|_=>X end.
Definition at_model G b q Q n B x v len L u d j z X E (mq:derives G(conditions Q))(fund:derives G(room Q X d))(fr:derives G(frame q))
 (source:sc G (Succ n)B)(sn:derives G(Le n E))(sb:derives G(Le B E))(bound:derives G(Le(Exp(Succ(q 0)))E))(bs:derives G(Le(rawcap E)(syntax_bound Q)))
 (bx:derives G(Le(rawcap E)X))(bn:derives G(Le n X))(bu:derives G(Le u X))(price:derives G(Le(cost q)(syntax_bound Q)))
 (initial:derives G(row(syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)b n B x d u X))
 (history:derives G(hist(q 0)(q 5)n x v len L))(index:derives G(Le j len))(named:derives G(digit L (Succ(q 0))j z)):
 derives G(row(syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)b n B z d u X).
Proof.
 pose(p:=fields q n L len v Q B d u X).
 eapply(ArithmeticRankedHistoryAtDigit.at_digit G (physical b)p x j z);[|exact history|exact initial|exact index|exact named].
 intros J f m i a y hi da dy e ih;pose(Q1:=rename_parameters f Q).
 eapply(ArithmeticDevelopedOperandStep.step J Q1 (ren f q)b (rn f n)(rn f B)a y (rn f u)(rn f d)(rn f X)(rn f E));
 [lift m mq conditions_rename|lift m fund ArithmeticDevelopedReadbackFixed.room_ren|lift m fr ArithmeticParallelPassObservation.frame_rename|
 exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m source)|exact e|exact ih|exact(m _ sn)|exact(m _ sb)|
 eapply transitive;[exact(ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ dy)|exact(m _ bound)]| | |exact(m _ bn)|exact(m _ bu)|].
 - pose proof(m _ bs) as h;cbn [rename_formula] in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(m _ bx) as h;cbn [rename_formula] in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(m _ price) as h;cbn [rename_formula] in h;rewrite ArithmeticObservedPassScope.cost_ren in h;exact h.
Qed.
Definition seed G P Q b W R V H n B x t d u X (mp:derives G(conditions P))(mq:derives G(conditions Q))(fund:derives G(room Q X d))
 (mr:derives G(model W R(Succ W)))(mh:derives G(model V H(Succ V)))(cw:derives G(Le W(syntax_bound Q)))(cv:derives G(Le V(syntax_bound Q)))
 (sx:derives G(fact H(Succ V)Scope[n;x]))(subst:derives G(raw W R B x t))(reading:derives G(read P b n t d u))
 (bn:derives G(Le n X))(bt:derives G(Le t X))(bu:derives G(Le u X)):
 derives G(row(syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)b n B x d u X).
Proof.
 pose(orig:=original_model _ _ mq).
 eapply(ArithmeticDevelopedOperandRow.pack _ _ _ _ _ _ _ _ _ t);[eapply ArithmeticModelCarrier.original_fact;[exact cv|exact mh|exact orig|exact sx]|exact bt|
 eapply ArithmeticModelCarrier.original_fact;[exact cw|exact mr|exact orig|exact subst]|
 exact(ArithmeticDevelopedReadbackFixed.rebase G P Q b n t d u X d mp mq fund reading bn bt bu (reflexive G d))].
Qed.
Definition data (q:nat->term)n B:=sum[n;B;Exp(Succ(q 0))].
Definition width X n t u:=sum[n;t;u;rawcap X].
Theorem at_digit G P b q W R n B x t v len L d u j z Z (mp:derives G(conditions P))(fr:derives G(frame q))
 (sx:sc G n x)(source:sc G (Succ n) B)(mr:derives G(model W R(Succ W)))(subst:derives G(raw W R B x t))(rd:derives G(read P b n t d u))
 (history:derives G(hist(q 0)(q 5)n x v len L))(index:derives G(Le j len))(named:derives G(digit L (Succ(q 0))j z))
 (go:forall J f Q X,mv G J f->derives J(conditions Q)->derives J(row(syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)
 b(rn f n)(rn f B)(rn f z)(rn f d)(rn f u)X)->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct sx as [V [H [mh scoped]]];pose(E:=data q n B);pose(X:=width E n t u).
 pose(A:=sum[ArithmeticReadbackRecoveryBounds.destination X d;ArithmeticReadbackRecoveryBounds.normal X d;rawcap E;cost q;W;V]).
 eapply (ArithmeticSourceModelWitnesses.with_model G A);intros J f U N T S m _ _ _ _ mq.
 pose(Q:=ArithmeticTypedModelSyntax.instance (rn f A)U N T S).
 assert(sr:derives J(Le(rn f A)(syntax_bound Q))) by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert(nr:derives J(Le(rn f A)(normal_bound Q))) by apply ArithmeticTypedModelSyntax.normal_cover.
 assert(sb:forall a,ArithmeticFusedZeroSelection.position a [ArithmeticReadbackRecoveryBounds.destination X d;ArithmeticReadbackRecoveryBounds.normal X d;rawcap E;cost q;W;V]->
 derives J(Le(rn f a)(syntax_bound Q))) by(intros a p;eapply transitive;[exact(m _ (ArithmeticFusedZeroSelection.component G _ a p))|exact sr]).
 assert(fund:derives J(room Q (rn f X)(rn f d))).
 { apply and_intro;[rewrite <-ArithmeticReadbackRecoveryBounds.destination_rename;apply sb|rewrite <-ArithmeticReadbackRecoveryBounds.normal_rename;
   eapply transitive;[apply(m (Le(ArithmeticReadbackRecoveryBounds.normal X d)A));unfold A;ArithmeticFusedZeroSelection.pick|exact nr]];
   repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]. }
 assert(cap:forall y,ArithmeticFusedZeroSelection.position y [n;t;u;rawcap E]->derives J(Le(rn f y)(rn f X))) by
 (intros y p;exact(m _ (ArithmeticFusedZeroSelection.component G _ y p))).
 assert(base:forall y,ArithmeticFusedZeroSelection.position y [n;B;Exp(Succ(q 0))]->derives J(Le(rn f y)(rn f E))) by
 (intros y p;exact(m _ (ArithmeticFusedZeroSelection.component G _ y p))).
 assert(initial:derives J(row(syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)b(rn f n)(rn f B)(rn f x)(rn f d)(rn f u)(rn f X))).
 { eapply(seed J (rename_parameters f P)Q b (rn f W)(rn f R)(rn f V)(rn f H) _ _ _ (rn f t));[lift m mp conditions_rename|exact mq|exact fund|
   lift m mr model_rename|lift m mh model_rename|apply sb|apply sb|lift m scoped fact_rename|lift m subst ArithmeticGuardedSubstitutionSweep.raw_ren|
   lift m rd ArithmeticDevelopedReadbackSupply.reading_ren|apply cap|apply cap|apply cap];repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]. }
 eapply(go J f Q (rn f X)m mq).
 eapply(at_model J b (ren f q)Q _ _ (rn f x)(rn f v)(rn f len)(rn f L) _ _ (rn f j) _ _ (rn f E)mq fund ltac:(lift m fr ArithmeticParallelPassObservation.frame_rename)
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m source));[apply base|apply base|apply(base (Exp(Succ(q 0))))|rewrite <-ArithmeticTermTowerBounds.iterate_rename;apply sb|
 rewrite <-ArithmeticTermTowerBounds.iterate_rename;apply cap|apply cap|apply cap|rewrite <-ArithmeticObservedPassScope.cost_ren;apply sb|
 exact initial|lift m history ArithmeticNormalHistorySyntax.history_rename|exact(m _ index)|lift m named ArithmeticBoundedDigitSubstitution.bounded_digit_rename];
 repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
Qed.
End ArithmeticDevelopedOperandHistory.
Print Assumptions ArithmeticDevelopedOperandHistory.at_digit.
