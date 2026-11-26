(** Read both grades carried across a physical retained-lambda pass. The
    two independent frame observations may use different rank observers,
    depth bounds and local contexts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticRankedGradeFunctionality ArithmeticRankedRedexProgram
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformLambdaView ArithmeticOccurrenceRouteAlternatives
 ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedZeroApplication ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySweepRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedOccurrenceCopySweepCode.ArithmeticFusedOccurrenceCopySweepCode.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam).
Local Abbreviation rk:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation view:=ArithmeticUniformLambdaView.parts. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation rank:=ArithmeticRankedRedexProgram.fact.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition reading G p q n A B l i j s k d m g al bl ag bg dom h h'
 (mp:derives G (models p))(mq:derives G (models q))
 (record:derives G (side (rk p)(p 4)n (lam A B)l i j s k))
 (obs:derives G (view q d m A B l g al bl ag bg dom h h')):
 derives G (And (Eq i dom)(Eq j bg)).
Proof.
 pose (et:=and_left _ _ _ record).
 pose (el:=and_left _ _ _ (and_right _ _ _ record)).
 pose (shape:=transitivity _ _ _ _ (symmetry _ _ _ el)(and_left _ _ _ obs)).
 pose (domain:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ shape)).
 pose (lb:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ shape)).
 pose (term:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et).
 pose (body:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ obs)))).
 assert (other:derives G (rank (q 4)(rk q)d (Succ m)(s(1+k))(s(4+k))bg h')).
 { eapply ArithmeticFactTransport.transport;[|exact body];repeat first [split|apply eq_reflexivity|exact tt|exact term|apply symmetry;exact lb]. }
 apply and_intro;[exact domain|].
 eapply (ArithmeticRankedGradeFunctionality.unique G (pars p)(pars q)(s(5+k))(Succ n)d(Succ m)
 (s(1+k))(s(4+k))j(s(6+k))bg h');[get mp|get mq|get record|exact other].
Qed.
Theorem compare G p q w n B u l D v a d m g al bl ag bg dom h h' e m' z al' bl' ag' bg' dom' j j'
 (mp:derives G (models p))(mq:derives G (models q))(mw:derives G (models w))
 (carried:derives G (keeps p n (lam B u) l (lam D v) a))
 (before:derives G (view q d m B u l g al bl ag bg dom h h'))
 (after:derives G (view w e m' D v a z al' bl' ag' bg' dom' j j')):
 derives G (And (Eq dom dom')(Eq bg bg')).
Proof.
 pose (packet0:=imp_elim _ _ _ carried (ArithmeticFusedZeroApplication.lambda_at G (lam B u) B u (eq_reflexivity G _))).
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch language G true (options p)(lam B u)l n (lam D v)a);[exact packet0|].
 intros K f s mv bounds data.
 pose proof (mv _ mp) as pp;rewrite ArithmeticUniformStampObservers.models_ren in pp.
 pose proof (mv _ mq) as qq;rewrite ArithmeticUniformStampObservers.models_ren in qq.
 pose proof (mv _ mw) as ww;rewrite ArithmeticUniformStampObservers.models_ren in ww.
 pose proof (mv _ before) as L;rewrite ArithmeticUniformLambdaView.parts_ren in L.
 pose proof (mv _ after) as R;rewrite ArithmeticUniformLambdaView.parts_ren in R.
 change (derives K (both (ren f(options p))(rn f(lam B u))(rn f l)(rn f n)(rn f(lam D v))(rn f a)s)) in data.
 rewrite !ArithmeticBinaryConstructors.binary_rename in data.
 pose (old:=reading K (ren f p)(ren f q)(rn f n)(rn f B)(rn f u)(rn f l)(s 0)(s 1)s 2
  (rn f d)(rn f m)(rn f g)(rn f al)(rn f bl)(rn f ag)(rn f bg)(rn f dom)(rn f h)(rn f h') pp qq ltac:(get data) L).
 pose (new:=reading K (ren f p)(ren f w)(rn f n)(rn f D)(rn f v)(rn f a)(s 0)(s 1)s 9
  (rn f e)(rn f m')(rn f z)(rn f al')(rn f bl')(rn f ag')(rn f bg')(rn f dom')(rn f j)(rn f j') pp ww ltac:(get data) R).
 cbn [rename_formula];apply and_intro;eapply transitivity;[apply symmetry;get old|get new|apply symmetry;get old|get new].
Qed.
End ArithmeticFusedOccurrenceCopySweepRead.
Print Assumptions ArithmeticFusedOccurrenceCopySweepRead.compare.
