(** At a literal selected-variable callee, the substituted normal lambda
    fires on the first greedy sweep. Retain the exact predecessor length
    and the three scoped digits from the original histories. *)
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits.
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticTypedShiftLambda ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticParallelPassObservation ArithmeticParallelPassNodeAgreement ArithmeticParallelPassViewSyntax ArithmeticFusedOuterPassLeaves
 ArithmeticReadbackParallelHistorySyntax ArithmeticReadbackParallelHistories ArithmeticReadbackParallelDigits ArithmeticNormalHistoryTraversal ArithmeticNormalHistorySyntax
 ArithmeticProjectedRawInput ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticCapturedSourceScopes ArithmeticCallBounds ArithmeticFusedHigherSelectedBody
 ArithmeticApplicationHistoryCases ArithmeticApplicationResidualCases ArithmeticFusedZeroFrameWitnesses ArithmeticSourceLocations ArithmeticScopedApplicationCases ArithmeticNeutralApplicationResiduals.
Module ArithmeticFusedHigherSelectedFirst.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation row:=ArithmeticNeutralApplicationResiduals.row. Local Abbreviation inputs:=ArithmeticScopedApplicationCases.inputs. Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation moved:=ArithmeticSourceLocations.moved. Local Abbreviation mdl:=ArithmeticSourceLocations.at_model.
Local Abbreviation whole:=ArithmeticReadbackParallelHistorySyntax.whole. Local Abbreviation left:=ArithmeticReadbackParallelHistorySyntax.left. Local Abbreviation right:=ArithmeticReadbackParallelHistorySyntax.right.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition exposed G p q n r u F V U k goal:=forall J g z f a,mv G J g->sc J (rn g n)f->sc J (rn g n)a->sc J (rn g n)z->
 derives J (Eq f (rn g U))->derives J (cap (ren g p)(ren g q)(ren g q)(rn g n)(rn g r)(rn g u)(rn g F)(rn g V)(rn g k) z f a)->derives J (rename_formula g goal).
Definition digits G p q n r u F V U k J K goal:=forall C g z f a,mv G C g->sc C (rn g n)f->sc C (rn g n)a->sc C (rn g n)z->
 derives C (Eq f (rn g U))->derives C (cap (ren g p)(ren g q)(ren g q)(rn g n)(rn g r)(rn g u)(rn g F)(rn g V)(rn g k) z f a)->
 derives C (ArithmeticBoundedDigits.digitF (rn g J)(Succ(rn g(q 0)))(rn g k) f)->derives C (ArithmeticBoundedDigits.digitF (rn g K)(Succ(rn g(q 0)))(rn g k) a)->derives C (rename_formula g goal).
Definition with_digits G e mid v W R p q s y I a J b K k X (fund:paid G e mid (s 5)v)(mp:derives G (conditions (mdl mid)))(st:derives G (inputs mid v W R p q s))
 (yw:derives G (row p (s 0)(s 2)(s 1)(s 5)(s 6)y I))(af:derives G (row q (s 0)(s 3)(s 1)(s 5)(s 7)a J))(ba:derives G (row q (s 0)(s 4)(s 1)(s 5)(s 8)b K))
 (enough:derives G (Eq (s 5)(Succ k)))(selected:derives G (Eq (s 3)(var Zero)))(functional:derives G (lam (s 1)))
 (use:digits G p q (s 0)(s 5)(s 6)(s 7)(s 8)(s 1)k J K X):derives G X.
Proof.
 pose (shape:=ArithmeticApplicationResidualCases.raw G p q q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ltac:(get st) ltac:(get st) ltac:(get st) ltac:(get st) yw af ba).
 assert (fr:derives G (frame q)) by (get st).
 assert (sub:derives G (ArithmeticParallelPassViewSyntax.contracted q (var Zero)(s 1)a)) by (eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ af)];repeat first [split|apply eq_reflexivity|exact selected|exact tt]).
 pose (chosen:=ArithmeticFusedHigherSelectedBody.hit G _ _ (s 1)a (and_left _ _ _ fr)sub).
 pose (o:=ArithmeticReadbackParallelDigits.slots p q q (s 0)(s 5)I J K Zero (s 6)(s 7)(s 8)(s 6)(s 7)(s 8)y a b).
 pose (pack:=ArithmeticReadbackParallelHistories.pack y a b).
 assert (limit:derives G (Le (Succ k)(s 5))) by (eapply right_equality;[apply symmetry;exact enough|apply reflexive]).
 eapply (ArithmeticReadbackParallelHistories.next_all G o ArithmeticBinaryConstructors.AppNode k pack);
 [intros [];first [exact (and_right _ _ _ yw)|exact (and_right _ _ _ af)|exact (and_right _ _ _ ba)]|exact limit| |].
 { intros []; (eapply ArithmeticNormalHistoryTraversal.digit_index;[exact enough|eapply ArithmeticNormalHistorySyntax.last;first [exact (and_right _ _ _ yw)|exact (and_right _ _ _ af)|exact (and_right _ _ _ ba)]]). }
 intros L g move nxt digs edges.
 pose proof (move _ st) as jt;rewrite ArithmeticScopedApplicationCases.inputs_ren in jt.
 pose proof (move _ mp) as mj;rewrite conditions_rename in mj;pose proof (move _ fr) as qj;rewrite frame_rename in qj.
 pose proof (move _ shape) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose (effect:=ArithmeticApplicationHistoryCases.computed L (ren g p)(ren g q)(ren g q)(rn g(s 0))(rn g y)(rn g a)(rn g b)(nxt whole)(nxt left)(nxt right) ltac:(get jt) qj qj eq (edges whole)(edges left)(edges right)).
 pose (leftstep:=ArithmeticParallelPassNodeAgreement.input L (ren g q)(rn g(s 0))(rn g a)(rn g(s 1))(nxt left)(move _ chosen)(or_right _ _ _ (edges left))).
 assert (nf:derives L (ArithmeticHereditaryNormalSyntax.normal (rename_parameters g(mdl mid))(rn g(s 0))(rn g(s 1)))) by (rewrite ArithmeticSourceLocations.at_model_rename;get jt).
 pose (pin:=ArithmeticFusedOuterPassLeaves.fix_normal L _ _ _ _ _ mj qj nf leftstep).
 assert (fired:derives L (ArithmeticParallelPassViewSyntax.beta (ren g p)(nxt left)(nxt right)(nxt whole))).
 { eapply or_elim;[exact effect| |apply here]. apply false_elim;eapply imp_elim;[eapply and_left;apply here|].
   eapply ArithmeticTypedShiftLambda.shape_equal;[apply under;exact pin|apply under;pose proof (move _ functional) as l;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in l;exact l]. }
 pose proof (move _ yw) as jy;rewrite ArithmeticNeutralApplicationResiduals.row_ren in jy.
 pose proof (move _ af) as ja;rewrite ArithmeticNeutralApplicationResiduals.row_ren in ja.
 pose proof (move _ ba) as jb;rewrite ArithmeticNeutralApplicationResiduals.row_ren in jb.
 pose (w0:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ move fund);pose (k0:=ArithmeticCallBounds.forget_successor _ _ _ (move _ limit)).
 Local Ltac scope_row row0 digit0 frame0 W1 R1 st1 w1 k1:=exists W1,R1;split;[get st1|eapply (ArithmeticCapturedSourceScopes.in_table _ _ _ _ _ frame0 _ _ _ _ _ _ _ _ _ _ w1);[ | |exact row0| | |exact k1|exact digit0| | ];get st1].
 eapply (use L g (nxt whole)(nxt left)(nxt right)move);[scope_row ja (digs left) (ren g q)(rn g W)(rn g R) jt w0 k0|scope_row jb (digs right)(ren g q)(rn g W)(rn g R) jt w0 k0|scope_row jy (digs whole)(ren g p)(rn g W)(rn g R) jt w0 k0|apply symmetry;exact pin| |exact (digs left)|exact (digs right)].
 apply and_intro;[exact (move _ limit)|apply and_intro;[exact fired|apply and_intro;[|apply and_intro]]].
 - eapply (ArithmeticApplicationHistoryCases.suffix _ (ren g p));[exact (and_right _ _ _ jy)|exact (move _ limit)|exact (digs whole)].
 - eapply (ArithmeticApplicationHistoryCases.suffix _ (ren g q));[exact (and_right _ _ _ ja)|exact (move _ limit)|exact (digs left)].
 - eapply (ArithmeticApplicationHistoryCases.suffix _ (ren g q));[exact (and_right _ _ _ jb)|exact (move _ limit)|exact (digs right)].
Qed.
Theorem from_rows G e mid v W R p q s y I a J b K k X (fund:paid G e mid (s 5)v)(mp:derives G (conditions (mdl mid)))(st:derives G (inputs mid v W R p q s))
 (yw:derives G (row p (s 0)(s 2)(s 1)(s 5)(s 6)y I))(af:derives G (row q (s 0)(s 3)(s 1)(s 5)(s 7)a J))(ba:derives G (row q (s 0)(s 4)(s 1)(s 5)(s 8)b K))
 (enough:derives G (Eq (s 5)(Succ k)))(selected:derives G (Eq (s 3)(var Zero)))(functional:derives G (lam (s 1)))
 (use:exposed G p q (s 0)(s 5)(s 6)(s 7)(s 8)(s 1)k X):derives G X.
Proof.
 eapply (with_digits G e mid v W R p q s y I a J b K k X fund mp st yw af ba enough selected functional).
 intros C g z f arg m sf sa sz pin run _ _;exact (use C g z f arg m sf sa sz pin run).
Qed.
End ArithmeticFusedHigherSelectedFirst.
Print Assumptions ArithmeticFusedHigherSelectedFirst.from_rows.
