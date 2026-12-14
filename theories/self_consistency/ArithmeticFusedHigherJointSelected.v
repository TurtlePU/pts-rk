(** When the source callee is the selected variable, keep the common
    physical cursor of the two child digits at the actual first firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticProjectedRawInput ArithmeticParallelPassObservation
 ArithmeticDomainSyntax ArithmeticSourceLocations ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroFrameWitnesses
 ArithmeticScopedApplicationCases ArithmeticNeutralApplicationResiduals ArithmeticApplicationResidualCases ArithmeticResidualTriple ArithmeticTypedSourceParallelContractum
 ArithmeticParallelPassViewSyntax ArithmeticParallelRoundResources ArithmeticTowerFixedIteration ArithmeticCallBounds ArithmeticGuardedJointSourceRoom ArithmeticGuardedJointSourceCursor
 ArithmeticGuardedJointCursor ArithmeticFusedHigherSelectedFirst ArithmeticFusedHigherSelectedSource ArithmeticSourceBetaLeafCases ArithmeticSelectedSourceHistories ArithmeticParallelPassBounds.
Module ArithmeticFusedHigherJointSelected.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture. Local Abbreviation cursor:=ArithmeticGuardedJointCursor.cursor. Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation extra e mid r:=(Le (ArithmeticParallelRoundResources.last (ArithmeticTowerFixedIteration.advance 155 (ArithmeticProjectedSweepWindow.start_at mid))r)(e 3)).
Local Abbreviation inputs:=ArithmeticScopedApplicationCases.inputs. Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations. Local Abbreviation row:=ArithmeticNeutralApplicationResiduals.row.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation triple:=ArithmeticResidualTriple.Input. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation slots:=ArithmeticFusedHigherSelectedSource.slots.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Local Ltac lift m h law:=let e:=fresh in pose proof (m _ h) as e;rewrite law in e;exact e.
Local Ltac extra_up m h:=let ex:=fresh in pose proof (m _ h) as ex;unfold ArithmeticParallelRoundResources.last in ex;cbn [rename_formula rename_term] in ex;unfold ArithmeticProjectedSweepWindow.start_at in ex;rewrite !ArithmeticTowerFixedIteration.advance_rename in ex;exact ex.
Definition hit G (e:nat->term)p q n r u F V U k X:=forall J g z f a,mv G J g->sc J (rn g n)f->sc J (rn g n)a->sc J (rn g n)z->
 derives J (Eq f(rn g U))->derives J (cap (ren g p)(ren g q)(ren g q)(rn g n)(rn g r)(rn g u)(rn g F)(rn g V)(rn g k)z f a)->
 derives J (cursor (rn g(e 3))(rn g(e 4))(rn g(e 5))(rn g(e 6))(rn g n)(rn g k)f a)->derives J (rename_formula g X).
Definition up G e p q n r u F V U k X J g (m:mv G J g)(go:hit G e p q n r u F V U k X):hit J (ren g e)(ren g p)(ren g q)(rn g n)(rn g r)(rn g u)(rn g F)(rn g V)(rn g U)(rn g k)(rename_formula g X).
Proof.
 intros C l z f a more sf sa sz pin run clk;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite !ArithmeticEquality.rename_term_comp in sf,sa,sz;cbn [rename_formula] in pin;rewrite ArithmeticEquality.rename_term_comp in pin.
 eapply (go C (fun i=>l(g i))z f a (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m more)sf sa sz pin).
 - eapply (eq_rect _ (derives C)run);unfold cap,ArithmeticParallelPassViewSyntax.beta,ArithmeticParallelPassViewSyntax.radius,ArithmeticParallelPassViewSyntax.beta_body,ArithmeticParallelPassViewSyntax.contracted,ren;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
 - unfold ren in clk;repeat rewrite ArithmeticEquality.rename_term_comp in clk;exact clk.
Defined.
Definition at_rows G e mid v W R p q s y J b I a K k X (win:paid G e mid (s 5)v)(mp:derives G (conditions(at_model mid)))(st:derives G (inputs mid v W R p q s))(budget:derives G (extra e mid(s 5)))
 (yw:derives G (row p (s 0)(s 2)(s 1)(s 5)(s 6)y J))(bf:derives G (row q (s 0)(s 3)(s 1)(s 5)(s 7)b I))(ar:derives G (row q (s 0)(s 4)(s 1)(s 5)(s 8)a K))
 (pos:derives G (Eq (s 5)(Succ k)))(sel:derives G (Eq (s 3)(var Zero)))(fn:derives G (lam(s 1)))(go:hit G e p q(s 0)(s 5)(s 6)(s 7)(s 8)(s 1)k X):derives G X.
Proof.
 eapply (ArithmeticFusedHigherSelectedFirst.with_digits G e mid v W R p q s y J b I a K k X win mp st yw bf ar pos sel fn).
 intros C g z f x m sf sa sz pinned run df dx;eapply (go C g z f x m sf sa sz pinned run).
 pose (win0:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m win).
 eapply (ArithmeticGuardedJointSourceCursor.at_digit C (ren g e)(moved g mid)(rn g v)(rn g W)(rn g R)(ren g p)(ren g q)(ren g s)(rn g b)(rn g I)(rn g a)(rn g K)(rn g k)f x win0).
 - extra_up m budget.
 - lift m st ArithmeticScopedApplicationCases.inputs_ren.
 - lift m bf ArithmeticNeutralApplicationResiduals.row_ren.
 - lift m ar ArithmeticNeutralApplicationResiduals.row_ren.
 - apply ArithmeticCallBounds.forget_successor;eapply right_equality;[apply symmetry;exact (m _ pos)|apply reflexive].
 - exact df.
 - exact dx.
Qed.
Definition analyze G e mid v W R p q s j l h k X (env:ArithmeticFusedHigherSelectedSource.basis G e mid v W R p q s j)(budget:derives G (extra e mid(s 5)))
 (bf:derives G (next q(s 0)(s 3)(s 1)l(s 5)(s 7)))(ar:derives G (next q(s 0)(s 4)(s 1)h(s 5)(s 8)))
 (pos:derives G (Eq (s 5)(Succ k)))(sel:derives G (Eq (s 3)(var Zero)))(fn:derives G (lam(s 1)))(go:hit G e p q(s 0)(s 5)(s 6)(s 7)(s 8)(s 1)k X):derives G X.
Proof.
 destruct env as [mp win st subject].
 eapply (ArithmeticResidualTriple.three G (triple p(s 0)(s 2)(s 1)(s 5)(s 6)j)(triple q(s 0)(s 3)(s 1)(s 5)(s 7)l)(triple q(s 0)(s 4)(s 1)(s 5)(s 8)h));[exact subject|exact bf|exact ar|].
 intros J f y I b L a K m t0 b0 a0;pose proof (m _ mp) as m0;rewrite conditions_rename,at_model_rename in m0.
 pose proof (m _ sel) as selected;cbn [rename_formula] in selected;rewrite ArithmeticArgumentPruning.unary_rename in selected.
 eapply (at_rows J (ren f e)(moved f mid)(rn f v)(rn f W)(rn f R)(ren f p)(ren f q)(ren f s)y I b L a K (rn f k));
 [exact (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m win)|exact m0|lift m st ArithmeticScopedApplicationCases.inputs_ren|extra_up m budget|
 exact t0|exact b0|exact a0|exact (m _ pos)|exact selected|lift m fn ArithmeticTypedEnvironmentSyntax.lambda_rename|exact (up _ _ _ _ _ _ _ _ _ _ _ _ _ _ m go)].
Qed.
Theorem literal G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K k0 X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))
 (pos:derives G (Eq (p 12)(Succ k0)))(sel:derives G (Eq f(var Zero)))(fn:derives G (lam(wx 7)))
 (go:hit G e (shr v q)(shr v q0)(p 2)(p 12)u F V(wx 7)k0 X):derives G X.
Proof.
 eapply (analyze G e w v (syntax_bound(at_model b))(syntax_table(at_model b))(shr v q)(shr v q0)(slots (p 2)(wx 7)(wt 7)f arg(p 12)u F V) j I K k0 X).
 - exact (ArithmeticFusedHigherSelectedSource.prepare G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V O E P0).
 - exact (ArithmeticGuardedJointSourceRoom.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O).
 - field HF.
 - field HA.
 - exact pos.
 - exact sel.
 - exact fn.
 - exact go.
Qed.
End ArithmeticFusedHigherJointSelected.
Print Assumptions ArithmeticFusedHigherJointSelected.literal.
