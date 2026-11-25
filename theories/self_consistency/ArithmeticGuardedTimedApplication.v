(** A positive computation exposes a neutral terminal operator or a real
    beta firing carrying the original operand scopes and a paid cursor. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticTypedSourceTransfer ArithmeticProjectedSweepWindow
 ArithmeticProjectedNormalSweeps ArithmeticProjectedRawInput ArithmeticCapturedSourceScopes ArithmeticApplicationResidualCases ArithmeticApplicationHistoryCases ArithmeticParallelPassBounds ArithmeticParallelPassObservation
 ArithmeticNeutralApplicationResiduals ArithmeticNormalHistorySyntax ArithmeticResidualTriple ArithmeticTypedSourceParallelContractum ArithmeticBinaryConstructors ArithmeticTermTowerBounds
 ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaApplicationParts ArithmeticTypedSourceImages ArithmeticSelectedSourceHistories ArithmeticDomainSyntax ArithmeticCallBounds
 ArithmeticParallelPassViewSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticSourceStageSelection.
From PTSrk.SelfConsistency Require Import ArithmeticTypedEnvironmentSyntax ArithmeticScopedApplicationCases ArithmeticGuardedJointSourceRoom ArithmeticGuardedJointCursor ArithmeticGuardedJointSourceCursor ArithmeticGuardedPositiveApplication ArithmeticParallelRoundResources ArithmeticTowerFixedIteration ArithmeticOrderDeductions.
Module ArithmeticGuardedTimedApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation row:=ArithmeticNeutralApplicationResiduals.row.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation capture:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation mods:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation it:=iterate.
Local Abbreviation app:=(binary TApp).
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Opaque iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Local Abbreviation inputs:=ArithmeticScopedApplicationCases.inputs.
Local Abbreviation inputs_ren:=ArithmeticScopedApplicationCases.inputs_ren.
Local Abbreviation cursor:=ArithmeticGuardedJointCursor.cursor.
Local Abbreviation extra e mid r:=(Le (ArithmeticParallelRoundResources.last (ArithmeticTowerFixedIteration.advance 155 (ArithmeticProjectedSweepWindow.start_at mid))r)(e 3)).
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Definition exposed G (e:nat->term) p q n r u F A X:=forall J g k z f a,ext G J g->sc J (rn g n) f->sc J (rn g n) a->sc J (rn g n) z->
 derives J (capture (ren g p)(ren g q)(ren g q)(rn g n)(rn g r)(rn g u)(rn g F)(rn g A) k z f a)->derives J (cursor (rn g(e 3))(rn g(e 4))(rn g(e 5))(rn g(e 6))(rn g n) k f a)->derives J (rename_formula g X).
Definition up G e p q n r u F A X J g (m:ext G J g)(hit:exposed G e p q n r u F A X):
 exposed J (ren g e)(ren g p)(ren g q)(rn g n)(rn g r)(rn g u)(rn g F)(rn g A)(rename_formula g X).
Proof.
 intros K h k z f a mh sf sa sz c cu;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticEquality.rename_term_comp in sf,sa,sz;eapply (hit K (fun i=>h(g i)) k z f a (join _ _ _ _ _ m mh) sf sa sz).
 - eapply (eq_rect _ (derives K) c).
 unfold capture,ArithmeticParallelPassViewSyntax.beta,ArithmeticParallelPassViewSyntax.radius,ArithmeticParallelPassViewSyntax.beta_body,ArithmeticParallelPassViewSyntax.contracted,ren;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
 - unfold ren in cu;repeat rewrite ArithmeticEquality.rename_term_comp in cu;exact cu.
Qed.
Definition from_rows G e mid v W R p q s y I a J b K X (P:paid G e mid (s 5) v)(T:derives G (inputs mid v W R p q s))(room:derives G (extra e mid (s 5)))(pos:derives G (Le (Succ Zero)(s 5)))
 (Y:derives G (row p (s 0)(s 2)(s 1)(s 5)(s 6) y I))(A:derives G (row q (s 0)(s 3)(s 1)(s 5)(s 7) a J))(B:derives G (row q (s 0)(s 4)(s 1)(s 5)(s 8) b K))
 (plain:derives G (Imp (Not(lambda(s 7))) X))(hit:exposed G e p q (s 0)(s 5)(s 6)(s 7)(s 8) X):derives G X.
Proof.
 eapply (ArithmeticGuardedPositiveApplication.analyze G p q q (s 0) y a b (s 6)(s 7)(s 8)(s 5) I J K);[get T|get T|get T|get Y|get A|get B|eapply (ArithmeticApplicationResidualCases.raw G p q q);[get T|get T|get T|get T|exact Y|exact A|exact B]|exact pos|exact plain|].
 intros L g k z f u m kk d0 d1 d2 contraction;pose proof (m _ T) as t;rewrite inputs_ren in t;pose proof (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m P) as w0.
 pose proof (m _ Y) as wy;rewrite ArithmeticNeutralApplicationResiduals.row_ren in wy;pose proof (m _ A) as wa;rewrite ArithmeticNeutralApplicationResiduals.row_ren in wa;pose proof (m _ B) as wb;rewrite ArithmeticNeutralApplicationResiduals.row_ren in wb.
 pose proof (ArithmeticCallBounds.forget_successor _ _ _ kk) as k0.
 Local Ltac scope_row w0 m0 row0 digit0 frame0 k0:= eapply (ArithmeticCapturedSourceScopes.in_table _ _ _ _ _ frame0 _ _ _ _ _ _ _ _ _ _ w0);[ | |exact row0| | |exact k0|exact digit0| | ];get m0.
 eapply (hit L g k z f u m).
 - exists (rn g W),(rn g R);split;[get t|scope_row w0 t wa d1 (ren g q) k0].
 - exists (rn g W),(rn g R);split;[get t|scope_row w0 t wb d2 (ren g q) k0].
 - exists (rn g W),(rn g R);split;[get t|scope_row w0 t wy d0 (ren g p) k0].
 - apply and_intro;[exact kk|apply and_intro;[exact contraction|apply and_intro;[|apply and_intro]]].
   + eapply (ArithmeticApplicationHistoryCases.suffix _ (ren g p));[eapply and_right;exact wy|exact kk|exact d0].
   + eapply (ArithmeticApplicationHistoryCases.suffix _ (ren g q));[eapply and_right;exact wa|exact kk|exact d1].
   + eapply (ArithmeticApplicationHistoryCases.suffix _ (ren g q));[eapply and_right;exact wb|exact kk|exact d2].
 - pose proof (m _ room) as ex0;unfold ArithmeticParallelRoundResources.last in ex0;cbn [rename_formula rename_term] in ex0;unfold ArithmeticProjectedSweepWindow.start_at in ex0;rewrite !ArithmeticTowerFixedIteration.advance_rename in ex0.
   eapply (ArithmeticGuardedJointSourceCursor.at_digit L _ (moved g mid)(rn g v)(rn g W)(rn g R)(ren g p)(ren g q)(ren g s)
   (rn g a)(rn g J)(rn g b)(rn g K) k f u w0 ex0 t wa wb k0 d1 d2).
Qed.
Definition analyze G e mid v W R p q s h i j X (P:paid G e mid (s 5) v)(T:derives G (inputs mid v W R p q s))(room:derives G (extra e mid (s 5)))(pos:derives G (Le (Succ Zero)(s 5)))
 (Y:derives G (next p (s 0)(s 2)(s 1) h (s 5)(s 6)))(A:derives G (next q (s 0)(s 3)(s 1) i (s 5)(s 7)))(B:derives G (next q (s 0)(s 4)(s 1) j (s 5)(s 8)))
 (plain:derives G (Imp (Not(lambda(s 7))) X))(hit:exposed G e p q (s 0)(s 5)(s 6)(s 7)(s 8) X):derives G X.
Proof.
 eapply (ArithmeticResidualTriple.three G (ArithmeticResidualTriple.Input p (s 0)(s 2)(s 1)(s 5)(s 6) h)(ArithmeticResidualTriple.Input q (s 0)(s 3)(s 1)(s 5)(s 7) i)(ArithmeticResidualTriple.Input q (s 0)(s 4)(s 1)(s 5)(s 8) j));[exact Y|exact A|exact B|].
 intros J g y I a A0 b B0 m y0 a0 b0;eapply (from_rows J _ (moved g mid)(rn g v)(rn g W)(rn g R)(ren g p)(ren g q)(ren g s) y I a A0 b B0);[exact (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m P)|carry m T inputs_ren|pose proof (m _ room) as ex0;unfold ArithmeticParallelRoundResources.last in ex0;cbn [rename_formula rename_term] in ex0;unfold ArithmeticProjectedSweepWindow.start_at in ex0;rewrite !ArithmeticTowerFixedIteration.advance_rename in ex0;exact ex0|exact (m _ pos)|exact y0|exact a0|exact b0|pose proof (m _ plain) as pl;unfold Not in pl;cbn [rename_formula] in pl;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in pl;exact pl|exact (up G e p q _ _ _ _ _ _ J g m hit)].
Qed.
Theorem literal G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (pos:derives G (Le (Succ Zero)(p 12)))(plain:derives G (Imp (Not(lambda F)) X))(hit:exposed G e (shr v q)(shr v q0)(p 2)(p 12) u F V X):derives G X.
Proof.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as room;destruct room as [MP MQ inc sx nx pay aux depth context].
 pose proof (ArithmeticProjectedSweepWindow.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as funded.
 pose (extra0:=ArithmeticGuardedJointSourceRoom.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O).
 destruct O as [[tr orig bg rw da db dt dx] gr D0 frm0 wh ch];pose (s:=fun i=>nth i [p 2;wx 7;wt 7;f;arg;p 12;u;F;V] Zero).
 assert (nt:derives G (nf (at_model w)(Succ(p 2))(wt 7))) by (eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dt).
 pose proof (ArithmeticSourceBetaApplicationParts.children _ _ _ _ _ _ MP nt E) as kids.
 eapply (analyze G e w v (syntax_bound(at_model b))(syntax_table(at_model b))(shr v q)(shr v q0) s j I K);[exact funded| |exact extra0|exact pos|get wh|get HF|get HA|exact plain|exact hit].
 unfold inputs,s;cbn [nth];apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact MP|apply and_intro;[apply ArithmeticTypedSourceParallelContractum.shared_model;exact frm0|apply and_intro;[apply ArithmeticTypedSourceParallelContractum.shared_model;exact P0|apply and_intro;[exact (original_model _ _ MQ)|apply and_intro;[eapply transitive;[apply (height_monotone 201 1100);lia|exact pay]|apply and_intro;[eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dx|apply and_intro;[exact nt|apply and_intro;[get kids|apply and_intro;[get kids|exact E]]]]]]]]].
Qed.
End ArithmeticGuardedTimedApplication.
Print Assumptions ArithmeticGuardedTimedApplication.literal.
