(** Select the two real beta histories before asking for endpoint typing.
    The endpoint proof can use the literal source and both complete histories. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticSourceBetaDirect ArithmeticSourceTypedEndpoint ArithmeticSourceBetaDirectWindow ArithmeticSelectedSourceHistories ArithmeticSourceLocations
 ArithmeticSourceBetaGuard ArithmeticSourcePremiseInduction ArithmeticSourceModelWitnesses ArithmeticSourceBinderTrip ArithmeticSourceBinderDomain ArithmeticSourceBinderLayout
 ArithmeticSourceBetaWindow ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceReadbackWindow ArithmeticTypedSourceLocalSweeps ArithmeticTypedSourceLocalWindows
 ArithmeticSourceEqualityPackets ArithmeticSourceBetaChildren ArithmeticTypedSourceBetaDispatch ArithmeticTypedSourceImages ArithmeticParallelPassBounds ArithmeticTypedSourceParallelEntries
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticHereditaryNormalSetup.
Module ArithmeticSourceBetaSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation args:=ArithmeticSourceBetaChildren.params.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation answer:=ArithmeticSourceBetaDirect.answer.
Record basis G (e:fs) a b c r d i k w (p wa wc wt wx:fs):=Basis {
 trip:ArithmeticSourceBinderTrip.trip G e a b d i k w;
 origin:derives G (ArithmeticSourceBetaWindow.origin e a b c r d p);
 domain_basis:derives G (ArithmeticSourceBinderDomain.basis false e a d p);
 raw:derives G (ArithmeticSourceBetaChildren.raw e d p);
 domain:derives G (ArithmeticTypedSourceBetaDispatch.domain (at_model w) (args p) wa);
 codomain:derives G (ArithmeticTypedSourceBetaDispatch.cod (at_model w) (args p) wa wc);
 body:derives G (ArithmeticTypedSourceBetaDispatch.body (at_model w) (args p) wa wt);
 argument:derives G (ArithmeticTypedSourceBetaDispatch.argument (at_model w) (args p) wx)}.
Local Ltac carry m H rule:=let h:=fresh in pose proof (m _ H) as h;rewrite rule in h;rewrite ?at_model_rename in h;exact h.
Definition lift G e a b c r d i k w p wa wc wt wx J f (m:mv G J f) (X:basis G e a b c r d i k w p wa wc wt wx):
 basis J (act f e)(moved f a)(moved f b)(rn f c)(rn f r)(rn f d)(moved f i)(moved f k)(moved f w)(act f p)(act f wa)(act f wc)(act f wt)(act f wx).
Proof.
 destruct X as [tr o b0 raw0 A C T U];constructor;[exact (ArithmeticSourceBinderTrip.act _ _ _ _ _ _ _ _ _ _ m tr)|
 carry m o ArithmeticSourceBetaWindow.origin_rename|carry m b0 ArithmeticSourceBinderDomain.basis_rename|carry m raw0 ArithmeticSourceBetaChildren.raw_rename|
 pose proof (m _ A) as aa;unfold ArithmeticTypedSourceBetaDispatch.domain,ArithmeticSourceEqualityPackets.left_point in aa;rewrite ArithmeticTypedSourceImages.point_rename,at_model_rename,ArithmeticSourceBinderDomain.sort_rename in aa;exact aa|carry m C ArithmeticTypedSourceBetaDispatch.cod_rename|
 carry m T ArithmeticTypedSourceBetaDispatch.body_rename|carry m U ArithmeticTypedSourceBetaDispatch.arg_rename].
Defined.
Definition guard:=ArithmeticSourceBetaGuard.guard.
Definition guard_ren:=ArithmeticSourceBetaGuard.guard_ren.
Definition endpoints:=forall G e a b c r d i k w (p wa wc wt wx:fs) v q j h u z,
 basis G e a b c r d i k w p wa wc wt wx->derives G (digitF (e 6)(e 5)(final w (p 12)) v)->derives G (ready v q)->
 derives G (seen v q (p 2)(wa 7)(wt 7)(wx 7)(p 12) u j)->derives G (seen v q (p 2)(wa 7)(wc 7)(wx 7)(p 12) z h)->
 derives G (typed (at_model b) (p 2)(p 3) u z (p 13)).
Definition endpoints_with rich:=forall G e a b c r d i k w (p wa wc wt wx:fs) v q j h u z,
 basis G e a b c r d i k w p wa wc wt wx->derives G (guard rich e c p)->derives G (digitF (e 6)(e 5)(final w (p 12)) v)->derives G (ready v q)->
 derives G (seen v q (p 2)(wa 7)(wt 7)(wx 7)(p 12) u j)->derives G (seen v q (p 2)(wa 7)(wc 7)(wx 7)(p 12) z h)->
 derives G (typed (at_model b) (p 2)(p 3) u z (p 13)).
Definition without_guard (T:endpoints):endpoints_with false.
Proof. intros G e a b c r d i k w p wa wc wt wx v q j h u z B _;exact (T G e a b c r d i k w p wa wc wt wx v q j h u z B). Defined.
Definition at_digit_with rich G e a b c r d i k w p wa wc wt wx v (X:basis G e a b c r d i k w p wa wc wt wx)
 (V:derives G (digitF (e 6)(e 5)(final w (p 12)) v)) (extra:derives G (guard rich e c p)) (complete:endpoints_with rich):derives G (answer (at_model b) p).
Proof.
 destruct X as [tr o b0 raw0 da dc dt dx].
 pose proof (ArithmeticTypedSourceParallelFunding.beta G 384 ltac:(lia) e a b c r d i k w p tr o b0) as win.
 assert (ps:derives G (ArithmeticTypedSourceParallelEntries.parts (at_model w) (p 2)(wa 7)(wt 7)(wc 7)(wx 7))).
 { unfold ArithmeticTypedSourceParallelEntries.parts;apply and_intro;[|apply and_intro;[|apply and_intro]];
 eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;first [exact da|exact dt|exact dc|exact dx]. }
 pose proof (ArithmeticTypedSourceLocalSweeps.at_row G e w b _ _ _ _ _ _ v (ArithmeticSourceBinderTrip.segment tr) (ArithmeticSourceBinderTrip.body_paid tr) win V ps) as h.
 eapply ArithmeticSelectedSourceHistories.observers;[exact h|];intros J f q u z L K m rd hu hz;rewrite ArithmeticSourceBetaDirect.answer_ren,at_model_rename.
 pose proof (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m (Basis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr o b0 raw0 da dc dt dx)) as B.
 pose proof (m _ V) as atv;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ArithmeticTypedSourceLocalWindows.final_ren in atv.
 pose proof (complete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B ltac:(carry m extra guard_ren) atv rd hu hz) as t.
 destruct B as [tr' o' b' raw' da' dc' dt' dx'].
 exact (ArithmeticSourceBetaDirectWindow.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr' o' b' raw' da' dc' dt' dx' rd atv (and_right _ _ _ hu)(and_right _ _ _ hz)t).
Defined.
Theorem select_with rich G e a b c r d i k w p wa wc wt wx (X:basis G e a b c r d i k w p wa wc wt wx) (extra:derives G (guard rich e c p)) (complete:endpoints_with rich):derives G (answer (at_model b) p).
Proof.
 destruct X as [tr o b0 raw0 da dc dt dx].
 pose proof (ArithmeticTypedSourceParallelFunding.beta G 1178 ltac:(lia) e a b c r d i k w p tr o b0) as W.
 pose proof (ArithmeticTypedSourceReadbackWindow.room _ _ _ _ _ W) as H.
 assert (B:derives G (Le (final w (p 12)) (e 3))) by
 (eapply transitive;[apply (ArithmeticSourceBinderLayout.ordered 1100)|eapply transitive;[exact H|do 2 eapply and_left;exact (ArithmeticSourceBinderTrip.last tr)]]).
 eapply (ArithmeticSourceModelWitnesses.with_digit G (e 3)(e 4)(e 5)(e 6)(final w (p 12)) _ (ArithmeticSourceBinderTrip.segment tr) B);intros J f v m _ h.
 rewrite ArithmeticSourceBetaDirect.answer_ren,at_model_rename;rewrite ArithmeticTypedSourceLocalWindows.final_ren in h.
 eapply (at_digit_with rich);[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m (Basis _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr o b0 raw0 da dc dt dx))|exact h|carry m extra guard_ren|exact complete].
Qed.
Definition at_digit G e a b c r d i k w p wa wc wt wx v (X:basis G e a b c r d i k w p wa wc wt wx)
 (V:derives G (digitF (e 6)(e 5)(final w (p 12)) v)) (complete:endpoints):derives G (answer (at_model b) p):=
 at_digit_with false G e a b c r d i k w p wa wc wt wx v X V (eq_reflexivity _ _) (without_guard complete).
Definition select G e a b c r d i k w p wa wc wt wx (X:basis G e a b c r d i k w p wa wc wt wx) (complete:endpoints):derives G (answer (at_model b) p):=
 select_with false G e a b c r d i k w p wa wc wt wx X (eq_reflexivity _ _) (without_guard complete).
End ArithmeticSourceBetaSelection.
Print Assumptions ArithmeticSourceBetaSelection.select.
