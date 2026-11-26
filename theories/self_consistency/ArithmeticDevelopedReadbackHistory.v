(** At an arbitrary digit of a stored greedy history, recover the original
    normal output with a script at most as large, in a checker shared by all
    positions. No premise about the endpoint's shape or typing is needed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticDevelopedReadbackFixed ArithmeticDevelopedReadbackSupply ArithmeticFusedZeroSelection
 ArithmeticRankedHistoryAtDigit ArithmeticRankedHistoryDescent ArithmeticRankedOccurrenceInduction ArithmeticParallelPassObservation
 ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticSuperdevelopment ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticTypedModelSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticReadbackRecoveryBounds ArithmeticCheckerFacts.
Module ArithmeticDevelopedReadbackHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation read:=ArithmeticDevelopedReadbackSupply.reading.
Local Abbreviation cert:=ArithmeticDevelopedReadbackFixed.cert. Local Abbreviation room:=ArithmeticDevelopedReadbackFixed.room.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation sup:=ArithmeticSuperdevelopment.model. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Definition physical (b:bool):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive (fun p _ n t _ _ _=>cert (p 6)(p 7)b n t(p 8)(p 9)) _ _ _ _).
 - intros;apply ArithmeticDevelopedReadbackFixed.cert_bounded.
 - intros;rewrite (H 6),(H 7),(H 8),(H 9);reflexivity.
 - intros;apply ArithmeticDevelopedReadbackFixed.cert_ren.
 - intros;apply ArithmeticDevelopedReadbackFixed.cert_sub.
Defined.
Definition fields (q:nat->term) n L len v Q d u (i:nat):=match i with
 |0=>q 0|1=>q 5|2=>n|3=>L|4=>len|5=>v|6=>normal_bound Q|7=>normal_table Q|8=>d|_=>u end.
Definition width (q:nat->term)n t u:=sum[n;t;u;Exp(Succ(q 0))].
Local Ltac lift m a law:=let h:=fresh in pose proof(m _ a) as h;rewrite law in h;exact h.
Definition supplied G b q P Q H n t v len L u d j z X (mp:derives G(conditions P))(mq:derives G(conditions Q))(fund:derives G(room Q X d))
 (fr:derives G(frame q))(sh:derives G(sup (syntax_bound Q)(syntax_table Q)(Succ(syntax_bound Q))H))
 (outer:derives G(Le(q 0)(syntax_bound Q)))(inner:derives G(Le(q 2)(syntax_bound Q)))(cap:derives G(Le(Exp(Succ(q 0)))X))
 (bn:derives G(Le n X))(bt:derives G(Le t X))(bu:derives G(Le u X))
 (rd:derives G(read P b n t d u))(history:derives G(hist(q 0)(q 5)n t v len L))
 (index:derives G(Le j len))(named:derives G(digit L (Succ(q 0))j z)):derives G(cert(normal_bound Q)(normal_table Q)b n z d u).
Proof.
 pose(p:=fields q n L len v Q d u).
 assert(step:ArithmeticRankedHistoryDescent.rule G (physical b)p).
 { intros J f m i x y hi dx dy edge ih.
   eapply(ArithmeticDevelopedReadbackFixed.one J (rename_parameters f Q)b (ren f q)(rn f(syntax_bound Q))(rn f(syntax_table Q))(rn f H)
   (rn f n)x y (rn f u)(rn f X)(rn f d));[lift m mq conditions_rename|lift m fund ArithmeticDevelopedReadbackFixed.room_ren|
   lift m fr ArithmeticParallelPassObservation.frame_rename|exact(original_model _ _ ltac:(lift m mq conditions_rename))|
   lift m sh ArithmeticSuperdevelopment.model_rename|exact(m _ outer)|exact(m _ inner)|exact edge|exact(m _ bn)| |exact(m _ bu)|exact ih].
   eapply transitive;[exact(ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ dy)|exact(m _ cap)]. }
 exact(ArithmeticRankedHistoryAtDigit.at_digit G (physical b)p t j z step history
 (ArithmeticDevelopedReadbackFixed.rebase G P Q b n t d u X d mp mq fund rd bn bt bu (reflexive G d))index named).
Qed.
Definition fresh_super G Q Z (go:forall J f H,mv G J f->derives J(sup(rn f(syntax_bound Q))(rn f(syntax_table Q))(Succ(rn f(syntax_bound Q)))H)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact(ArithmeticSuperdevelopment.exists_model G (syntax_bound Q)(syntax_table Q)(Succ(syntax_bound Q)))|].
 eapply (go _ S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right;apply here].
Qed.
Theorem at_digit G P b q n t v len L u d j z Z (mp:derives G(conditions P))(fr:derives G(frame q))
 (rd:derives G(read P b n t d u))(history:derives G(hist(q 0)(q 5)n t v len L))
 (index:derives G(Le j len))(named:derives G(digit L (Succ(q 0))j z))
 (go:forall J f Q,mv G J f->derives J(conditions Q)->derives J(cert(normal_bound Q)(normal_table Q)b(rn f n)(rn f z)(rn f d)(rn f u))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(X:=width q n t u);pose(B:=sum[ArithmeticReadbackRecoveryBounds.destination X d;ArithmeticReadbackRecoveryBounds.normal X d;q 0;q 2]).
 eapply (ArithmeticSourceModelWitnesses.with_model G B);intros J f R N T A m _ _ _ _ mq.
 pose(Q:=ArithmeticTypedModelSyntax.instance (rn f B)R N T A).
 assert(sr:derives J(Le(rn f B)(syntax_bound Q))) by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert(nr:derives J(Le(rn f B)(normal_bound Q))) by apply ArithmeticTypedModelSyntax.normal_cover.
 assert(sx:derives G(Le(ArithmeticReadbackRecoveryBounds.destination X d)B)) by(unfold B;ArithmeticFusedZeroSelection.pick).
 assert(nx:derives G(Le(ArithmeticReadbackRecoveryBounds.normal X d)B)) by(unfold B;ArithmeticFusedZeroSelection.pick).
 assert(fund:derives J(room Q (rn f X)(rn f d))).
 { apply and_intro;[eapply transitive;[|exact sr];pose proof(m _ sx) as e;cbn [rename_formula] in e;rewrite ArithmeticReadbackRecoveryBounds.destination_rename in e;exact e|
   eapply transitive;[|exact nr];pose proof(m _ nx) as e;cbn [rename_formula] in e;rewrite ArithmeticReadbackRecoveryBounds.normal_rename in e;exact e]. }
 eapply(fresh_super J Q _);intros K g H more sh;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun i=>g(f i));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof(more _ mq) as mk;rewrite conditions_rename in mk.
 eapply(go K fg (rename_parameters g Q)both mk).
 eapply(supplied K b (ren fg q)(rename_parameters fg P)(rename_parameters g Q)H _ (rn fg t)(rn fg v)(rn fg len)(rn fg L) _ _ (rn fg j) _ (rn fg X)).
 - lift both mp conditions_rename.
 - exact mk.
 - pose proof(more _ fund) as e;rewrite ArithmeticDevelopedReadbackFixed.room_ren,!rename_term_comp in e;exact e.
 - lift both fr ArithmeticParallelPassObservation.frame_rename.
 - exact sh.
 - eapply transitive;[apply(both (Le(q 0)B));unfold B;ArithmeticFusedZeroSelection.pick|pose proof(more _ sr) as e;cbn [rename_formula] in e;rewrite rename_term_comp in e;exact e].
 - eapply transitive;[apply(both (Le(q 2)B));unfold B;ArithmeticFusedZeroSelection.pick|pose proof(more _ sr) as e;cbn [rename_formula] in e;rewrite rename_term_comp in e;exact e].
 - apply(both (Le(Exp(Succ(q 0)))X));unfold X,width;ArithmeticFusedZeroSelection.pick.
 - apply(both (Le n X));unfold X,width;ArithmeticFusedZeroSelection.pick.
 - apply(both (Le t X));unfold X,width;ArithmeticFusedZeroSelection.pick.
 - apply(both (Le u X));unfold X,width;ArithmeticFusedZeroSelection.pick.
 - lift both rd ArithmeticDevelopedReadbackSupply.reading_ren.
 - lift both history ArithmeticNormalHistorySyntax.history_rename.
 - exact(both _ index).
 - lift both named ArithmeticBoundedDigitSubstitution.bounded_digit_rename.
Qed.
End ArithmeticDevelopedReadbackHistory.
Print Assumptions ArithmeticDevelopedReadbackHistory.at_digit.
