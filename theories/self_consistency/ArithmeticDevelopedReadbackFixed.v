(** Reuse one checker on successive physical digits. Its dimensions depend
    on the bounded term fields and original script, independently of the
    checker used to prove the intervening superdevelopment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticReadbackFunctionSyntax
 ArithmeticReadbackRecoveryBounds ArithmeticUniformReadbackRecovery ArithmeticDevelopedReadback ArithmeticDevelopedReadbackSupply
 ArithmeticSuperdevelopment ArithmeticSuperdevelopmentBinder ArithmeticGuardedSubstitutionSweep ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticWorkerBodyParallelProgram ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticDigitSubstitution.
Module ArithmeticDevelopedReadbackFixed.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation read:=ArithmeticDevelopedReadbackSupply.reading. Local Abbreviation dst:=ArithmeticReadbackRecoveryBounds.destination.
Local Abbreviation aux:=ArithmeticReadbackRecoveryBounds.normal. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Definition tables (W T:term) (i:nat):=match i with 12=>W|_=>T end.
Definition cert W T b n t d u:=ArithmeticDevelopedReadback.result (tables W T)b n t d u.
Lemma cert_ren W T b n t d u f:rename_formula f(cert W T b n t d u)=cert (rn f W)(rn f T)b(rn f n)(rn f t)(rn f d)(rn f u).
Proof. apply ArithmeticDevelopedReadback.result_ren. Qed.
Lemma cert_sub W T b n t d u f:subst_formula f(cert W T b n t d u)=cert (st f W)(st f T)b(st f n)(st f t)(st f d)(st f u).
Proof. apply ArithmeticDevelopedReadback.result_sub. Qed.
Lemma cert_bounded W T b n t d u:bounded(cert W T b n t d u).
Proof. unfold cert,ArithmeticDevelopedReadback.result;apply bounded_ex,ArithmeticNormalizedFacts.fact_bounded. Qed.
Definition room Q X d:=And(Le(dst X d)(syntax_bound Q))(Le(aux X d)(normal_bound Q)).
Lemma room_ren Q X d f:rename_formula f(room Q X d)=room(rename_parameters f Q)(rn f X)(rn f d).
Proof. unfold room;cbn [rename_formula];rewrite ArithmeticReadbackRecoveryBounds.destination_rename,ArithmeticReadbackRecoveryBounds.normal_rename;reflexivity. Qed.
Local Ltac lift m h law:=let k:=fresh in pose proof(m _ h) as k;rewrite law in k;exact k.
Definition rebase G P Q b n t c u X d (mp:derives G(conditions P))(mq:derives G(conditions Q))(fund:derives G(room Q X d))
 (rd:derives G(read P b n t c u))(bn:derives G(Le n X))(bt:derives G(Le t X))(bu:derives G(Le u X))(cd:derives G(Le c d)):
 derives G(cert (normal_bound Q)(normal_table Q)b n t d u).
Proof.
 eapply (ArithmeticDevelopedReadback.pack G (tables (normal_bound Q)(normal_table Q))b n t d u c);[exact cd|].
 exact(ArithmeticUniformReadbackRecovery.recover G (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P) X d
 (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)b n t c u (original_model _ _ mp)(normal_model _ _ mp)
 (original_model _ _ mq)(normal_model _ _ mq)(and_left _ _ _ fund)(and_right _ _ _ fund)rd bn bt cd bu).
Qed.
Definition across G Q b V W R H n t y u X d (mq:derives G(conditions Q))(fund:derives G(room Q X d))
 (mr:derives G(ArithmeticCheckerFacts.model W R(Succ W)))(mh:derives G(ArithmeticSuperdevelopment.model V R(Succ W)H))
 (dev:derives G(ArithmeticSuperdevelopmentBinder.observed V H n t y))
 (bn:derives G(Le n X))(by0:derives G(Le y X))(bu:derives G(Le u X))
 (has:derives G(cert(normal_bound Q)(normal_table Q)b n t d u)):derives G(cert(normal_bound Q)(normal_table Q)b n y d u).
Proof.
 eapply(ArithmeticDevelopedReadback.open_result _ _ _ _ _ _ _ _ has);intros J f c m fee rd;rewrite cert_ren.
 pose proof(m _ mq) as mq1;rewrite conditions_rename in mq1.
 eapply(ArithmeticDevelopedReadbackSupply.forward J (rename_parameters f Q)b (rn f n)(rn f t)c(rn f u)(rn f y)(rn f V)(rn f W)(rn f R)(rn f H) _
 mq1 rd ltac:(lift m mr ArithmeticCheckerFacts.model_rename) ltac:(lift m mh ArithmeticSuperdevelopment.model_rename)
 ltac:(lift m dev ArithmeticSuperdevelopmentBinder.observed_rename)).
 intros K g P e more mp incl ec got;rewrite cert_ren.
 pose(comp:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more);pose(Q1:=rename_parameters g(rename_parameters f Q)).
 assert(covers:derives K(room Q1 (rn g(rn f X))(rn g(rn f d)))) by (pose proof(more _ (m _ fund)) as a;rewrite !room_ren in a;exact a).
 eapply(rebase K P Q1 b _ _ e _ _ _ mp ltac:(lift more mq1 conditions_rename)covers);[exact got|exact(more _ (m _ bn))|exact(more _ (m _ by0))|exact(more _ (m _ bu))|eapply transitive;[exact ec|exact(more _ fee)]].
Qed.
Definition one G Q b q W R H n t y u X d (mq:derives G(conditions Q))(fund:derives G(room Q X d))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (mr:derives G(ArithmeticCheckerFacts.model W R(Succ W)))(mh:derives G(ArithmeticSuperdevelopment.model W R(Succ W)H))
 (out0:derives G(Le(q 0)W))(inside:derives G(Le(q 2)W))(act:derives G(ArithmeticParallelPassObservation.actual q n t y))
 (bn:derives G(Le n X))(by0:derives G(Le y X))(bu:derives G(Le u X))
 (has:derives G(cert(normal_bound Q)(normal_table Q)b n t d u)):derives G(cert(normal_bound Q)(normal_table Q)b n y d u).
Proof.
 pose(dev:=ArithmeticGuardedSubstitutionSweep.promote G q W R H n t y frame mr mh out0 inside act).
 exact(across G Q b W W R H n t y u X d mq fund mr mh (or_right _ _ _ dev) bn by0 bu has).
Qed.
End ArithmeticDevelopedReadbackFixed.
Print Assumptions ArithmeticDevelopedReadbackFixed.one.
