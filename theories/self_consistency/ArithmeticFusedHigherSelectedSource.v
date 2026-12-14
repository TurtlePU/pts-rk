(** Open the original three next records and locate the first contracted
    digit whenever the source callee is the selected variable and the
    replacing operand is a normal lambda. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticSourceLocations
 ArithmeticTypedSourceTransfer ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticProjectedRawInput ArithmeticCapturedSourceScopes
 ArithmeticApplicationResidualCases ArithmeticApplicationHistoryCases ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax
 ArithmeticNeutralApplicationResiduals ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticResidualTriple ArithmeticTypedSourceParallelContractum
 ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaApplicationParts
 ArithmeticTypedSourceImages ArithmeticSelectedSourceHistories ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticSourceStageSelection ArithmeticScopedApplicationCases
 ArithmeticFactTransport ArithmeticLambdaWorkerProfile ArithmeticInductionSyntax ArithmeticClauseRenaming ArithmeticTypedEnvironmentSyntax ArithmeticBoundedDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticFusedHigherSelectedFirst ArithmeticArgumentPruning ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticDomainSyntax.
Module ArithmeticFusedHigherSelectedSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation row:=ArithmeticNeutralApplicationResiduals.row.
Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation inputs:=ArithmeticScopedApplicationCases.inputs.
Local Abbreviation exposed:=ArithmeticFusedHigherSelectedFirst.exposed.
Local Abbreviation next0:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation app:=(binary TApp).
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.

Definition up G p q n r u F V U k X J g (m:ext G J g)(go:exposed G p q n r u F V U k X):
 exposed J (ren g p)(ren g q)(rn g n)(rn g r)(rn g u)(rn g F)(rn g V)(rn g U)(rn g k)(rename_formula g X).
Proof.
 intros L h z f a lift sf sa sz eq run;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite !ArithmeticEquality.rename_term_comp in sf,sa,sz;cbn [rename_formula] in eq;rewrite ArithmeticEquality.rename_term_comp in eq.
 eapply (go L (fun i=>h(g i)) z f a (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m lift) sf sa sz eq).
 eapply (eq_rect _ (derives L) run);unfold cap,ArithmeticParallelPassViewSyntax.beta,ArithmeticParallelPassViewSyntax.radius,ArithmeticParallelPassViewSyntax.beta_body,ArithmeticParallelPassViewSyntax.contracted,ren;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
Defined.
Theorem analyze G e mid v W R p q s h i j k0 X
 (M:derives G (conditions (at_model mid)))(P:paid G e mid (s 5) v)(T:derives G (inputs mid v W R p q s))
 (Y:derives G (next0 p (s 0)(s 2)(s 1) h (s 5)(s 6)))
 (A:derives G (next0 q (s 0)(s 3)(s 1) i (s 5)(s 7)))
 (B:derives G (next0 q (s 0)(s 4)(s 1) j (s 5)(s 8)))
 (enough:derives G (Eq (s 5)(Succ k0)))(selected:derives G (Eq (s 3)(unary TVar Zero)))(functional:derives G (lambda (s 1)))
 (hit:exposed G p q (s 0)(s 5)(s 6)(s 7)(s 8)(s 1) k0 X):derives G X.
Proof.
 eapply (ArithmeticResidualTriple.three G (ArithmeticResidualTriple.Input p (s 0)(s 2)(s 1)(s 5)(s 6) h)
   (ArithmeticResidualTriple.Input q (s 0)(s 3)(s 1)(s 5)(s 7) i)(ArithmeticResidualTriple.Input q (s 0)(s 4)(s 1)(s 5)(s 8) j));[exact Y|exact A|exact B|].
 intros J g y I a A0 b B0 m y0 a0 b0.
 pose proof (m _ M) as mm;rewrite conditions_rename,at_model_rename in mm.
 pose proof (m _ selected) as sel;cbn [rename_formula] in sel;rewrite ArithmeticArgumentPruning.unary_rename in sel.
 pose proof (m _ functional) as fn;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in fn.
 eapply (ArithmeticFusedHigherSelectedFirst.from_rows J _ (moved g mid)(rn g v)(rn g W)(rn g R)(ren g p)(ren g q)(ren g s) y I a A0 b B0 (rn g k0));
 [exact (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m P)|exact mm|carry m T ArithmeticScopedApplicationCases.inputs_ren|exact y0|exact a0|exact b0|exact (m _ enough)|exact sel|exact fn|exact (up _ _ _ _ _ _ _ _ _ _ _ _ _ m hit)].
Qed.

Definition slots n U t f arg r u F V l:=nth l [n;U;t;f;arg;r;u;F;V] Zero.
Record basis G e mid v W R p q s j:=Basis {
 model:derives G (conditions (at_model mid)); funding:paid G e mid (s 5)v;
 operations:derives G (inputs mid v W R p q s); subject:derives G (next0 p (s 0)(s 2)(s 1)j(s 5)(s 6)) }.
Definition prepare G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 :basis G e w v (syntax_bound(at_model b))(syntax_table(at_model b))(shr v q)(shr v q0)(slots (p 2)(wx 7)(wt 7)f arg(p 12)u F V)j.
Proof.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as room;destruct room as [MP MQ inc sx nx pay aux depth context].
 pose proof (ArithmeticProjectedSweepWindow.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as funded.
 destruct O as [[tr orig bg rw da db dt dx] gr D0 frm0 wh ch];pose (s:=fun ii=>nth ii [p 2;wx 7;wt 7;f;arg;p 12;u;F;V] Zero).
 assert (nt:derives G (nf (at_model w)(Succ(p 2))(wt 7))) by (eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dt).
 pose proof (ArithmeticSourceBetaApplicationParts.children _ _ _ _ _ _ MP nt E) as kids.
 constructor;[exact MP|exact funded| |get wh].
 unfold inputs,ArithmeticScopedApplicationCases.inputs,slots;cbn [nth];apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact MP|apply and_intro;[apply ArithmeticTypedSourceParallelContractum.shared_model;exact frm0|apply and_intro;[apply ArithmeticTypedSourceParallelContractum.shared_model;exact P0|apply and_intro;[exact (original_model _ _ MQ)|apply and_intro;[eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 201 1100);lia|exact pay]|apply and_intro;[eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dx|apply and_intro;[exact nt|apply and_intro;[get kids|apply and_intro;[get kids|exact E]]]]]]]]].
Defined.
Theorem literal G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K k0 X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (enough:derives G (Eq (p 12)(Succ k0)))(selected:derives G (Eq f(unary TVar Zero)))(functional:derives G (lambda (wx 7)))
 (hit:exposed G (shr v q)(shr v q0)(p 2)(p 12) u F V (wx 7) k0 X):derives G X.
Proof.
 pose (basis0:=prepare G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V O E P0).
 destruct basis0 as [mp funded data term0].
 eapply (analyze G e w v (syntax_bound(at_model b))(syntax_table(at_model b))(shr v q)(shr v q0)
 (slots (p 2)(wx 7)(wt 7)f arg(p 12)u F V) j I K k0);[exact mp|exact funded|exact data|exact term0|get HF|get HA|exact enough|exact selected|exact functional|exact hit].
Qed.
End ArithmeticFusedHigherSelectedSource.
Print Assumptions ArithmeticFusedHigherSelectedSource.literal.
