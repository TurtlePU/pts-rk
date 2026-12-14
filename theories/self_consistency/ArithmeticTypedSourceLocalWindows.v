(** Construct the locally priced residuals of both genuine graded source
    windows and retain the digit and unused rows for subsequent deductions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitSubstitution ArithmeticClauseRenaming
 ArithmeticTermTowerBounds ArithmeticParallelTypedSpines ArithmeticTowerFixedIteration ArithmeticParallelRoundResources ArithmeticAdditionOrder ArithmeticSourceBinderLayout
 ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceParallelResiduals
 ArithmeticTypedSourceLocalSweeps ArithmeticFusedZeroFrameWitnesses ArithmeticTypedSourceApplicationWindow ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceGradeCertificate
 ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceBinderPackets ArithmeticSourceBinderTrip ArithmeticSourceBetaWindow ArithmeticSourceBinderDomain
 ArithmeticTypedSourceBetaDispatch ArithmeticSourceBetaChildren ArithmeticTypedSourceImages ArithmeticSourceEqualityPackets ArithmeticHereditaryNormalSetup.
Module ArithmeticTypedSourceLocalWindows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation acted:=(fun (f:nat->nat) (e:nat->term) i=>rename_term f (e i)).
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation win:=ArithmeticTypedSourceParallelFunding.window.
Local Abbreviation paid:=ArithmeticParallelTypedSpines.paid.
Local Abbreviation parts:=ArithmeticTypedSourceParallelEntries.parts.
Local Abbreviation cert:=ArithmeticTypedSourceParallelResiduals.certificate.
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation advance:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Lemma window_ren e mid stop offset r f:rename_formula f (win e mid stop offset r)=win (acted f e) (moved f mid) (moved f stop) offset (rename_term f r).
Proof. unfold win;cbn [rename_formula];rewrite ArithmeticParallelTypedSpines.paid_rename;unfold last;cbn [rename_term];rewrite !ArithmeticTowerFixedIteration.advance_rename,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma final_ren mid r f:rename_term f (final mid r)=final (moved f mid) (rename_term f r).
Proof. unfold final,last;cbn [rename_term];rewrite ArithmeticTowerFixedIteration.advance_rename;reflexivity. Qed.
Definition deliver G (e:nat->term) mid stop n a t C x r Z:=forall A f,mv G A f->forall v,
 derives A (Le v (rename_term f (e 4)))->
 derives A (digitF (rename_term f (e 6)) (rename_term f (e 5)) (final (moved f mid) (rename_term f r)) v)->
 derives A (Le (last (advance 306 (advance 384 (index (moved f mid)))) (Succ(rename_term f r))) (index (moved f stop)))->
 derives A (cert v (rename_term f n) (rename_term f a) (rename_term f t) (rename_term f C) (rename_term f x) (rename_term f r))->derives A (rename_formula f Z).
Definition staged G e mid stop n a t C x r Z (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid))
 (W:derives G (win e mid stop 384 (Succ r))) (N:derives G (parts (at_model mid) n a t C x))
 (go:deliver G e mid stop n a t C x r Z):derives G Z.
Proof.
 assert (K:derives G (Le (final mid r) (e 3))) by
 (eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,ArithmeticSourceBinderLayout.ordered|eapply and_left;eapply and_right;exact W]).
 eapply ex_elim;[eapply ArithmeticTowerRowSyntax.node_digits;eapply ArithmeticTowerRowSyntax.segment_node;[exact SG|exact K]|].
 match goal with |-derives (?A::?C0) _=>assert (m:mv G (A::C0) S) by (intros B Y;apply under,renaming;exact Y);pose proof (here C0 A) as z end.
 pose proof (and_right _ _ _ z) as d;unfold shift_term in d;rewrite final_ren in d.
 pose proof (m _ W) as w;rewrite window_ren in w.
 eapply (go _ S m (Var 0));[eapply and_left;exact z|exact d|eapply and_left;exact w|].
 eapply (ArithmeticTypedSourceLocalSweeps.at_row _ (acted S e) (moved S mid) (moved S stop));[carry m SG supplied_rename|
 carry m F ArithmeticSourceStageConstruction.funded_rename|exact w|exact d|].
 pose proof (m _ N) as nf;rewrite ArithmeticTypedSourceParallelEntries.parts_rename,at_model_rename in nf;exact nf.
Defined.
Theorem application G b e mid stop r d z C (p w:nat->term) mode Z
 (E:derives G (Eq (ArithmeticTypedSourceApplicationWindow.rule_code b z C (p 2) (p 3) (p 4) (p 5) (p 6) (p 7)) r))
 (SG:derives G (supplied e)) (F:derives G (ArithmeticSourceStageConstruction.funded e mid)) (O:derives G (ends e stop))
 (L:derives G (Le (Add (index mid) (ArithmeticTypedSourceApplicationReserve.reserve r d)) (index stop)))
 (D:derives G (ArithmeticTypedSourceApplicationCases.data (at_model mid) p mode w))
 (H:derives G (ArithmeticTypedSourceGradeCertificate.grade (at_model mid) (p 0) (p 1) (ArithmeticTypedSourceBinderPackets.pi (p 6) (p 7)) d))
 (go:deliver G e mid stop (p 0) (ArithmeticTypedSourceParallelEntries.annotation mode w) (ArithmeticTypedSourceParallelEntries.subject mode w) (w 11) (w 2) (w 15) Z):derives G Z.
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ F))))) as M.
 eapply staged;[exact SG|exact F|eapply ArithmeticTypedSourceParallelFunding.application_data;[lia|exact E|exact SG|exact F|exact O|exact L|exact M|exact D|exact H]|
 eapply ArithmeticTypedSourceParallelEntries.selected;[exact M|exact D]|exact go].
Qed.
Theorem beta G e a b c r d u v w (p wa wc wt wx:nat->term) Z (T:ArithmeticSourceBinderTrip.trip G e a b d u v w)
 (O:derives G (ArithmeticSourceBetaWindow.origin e a b c r d p)) (B:derives G (ArithmeticSourceBinderDomain.basis false e a d p))
 (HA:derives G (ArithmeticTypedSourceBetaDispatch.domain (at_model w) (ArithmeticSourceBetaChildren.params p) wa))
 (HC:derives G (ArithmeticTypedSourceBetaDispatch.cod (at_model w) (ArithmeticSourceBetaChildren.params p) wa wc))
 (HT:derives G (ArithmeticTypedSourceBetaDispatch.body (at_model w) (ArithmeticSourceBetaChildren.params p) wa wt))
 (HX:derives G (ArithmeticTypedSourceBetaDispatch.argument (at_model w) (ArithmeticSourceBetaChildren.params p) wx))
 (go:deliver G e w b (p 2) (wa 7) (wt 7) (wc 7) (wx 7) (p 12) Z):derives G Z.
Proof.
 eapply staged;[exact (ArithmeticSourceBinderTrip.segment T)|exact (ArithmeticSourceBinderTrip.body_paid T)|eapply ArithmeticTypedSourceParallelFunding.beta;[lia|exact T|exact O|exact B]| |exact go].
 unfold parts;apply and_intro;[|apply and_intro;[|apply and_intro]];eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;first [exact HA|exact HT|exact HC|exact HX].
Qed.
End ArithmeticTypedSourceLocalWindows.
Print Assumptions ArithmeticTypedSourceLocalWindows.application.
Print Assumptions ArithmeticTypedSourceLocalWindows.beta.
