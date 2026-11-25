(** The original selected-variable application at arbitrary parent grade
    at least two, when the substituted lambda binds a product of two sorts.
    All argument forms and all normalized lambda bodies are covered. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticTypedSourceTransfer
 ArithmeticNormalizedProgram ArithmeticSourceLocations ArithmeticSourceBetaLeafCases ArithmeticSourceBinderOffsets ArithmeticSourceTypedEndpoint ArithmeticCapturedIntermediate
 ArithmeticCapturedSourceApplication ArithmeticCapturedApplicationOrigin ArithmeticSelectedSourceHistories ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticNormalizedApplicationOrigin
 ArithmeticGuardedJointCursor ArithmeticGuardedJointHistoryBudget ArithmeticGuardedSourceChildTyping ArithmeticFusedHigherJointSelected ArithmeticFusedHigherJointVisible ArithmeticNeutralProductHistory.
Module ArithmeticFusedHigherJointVisibleRule.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation sort:=(unary TSort). Local Abbreviation var:=(unary TVar).
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen. Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation history:=ArithmeticCapturedApplicationOrigin.history. Local Abbreviation cursor:=ArithmeticGuardedJointCursor.cursor.
Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one).
Local Ltac lift m h name law:=pose proof (m _ h) as name;rewrite law in name.
Definition shape U a b body:=Eq U(lam (pi(sort a)(sort b))body).
Lemma shape_ren U a b t g:rename_formula g (shape U a b t)=shape (rn g U)(rn g a)(rn g b)(rn g t).
Proof. unfold shape;cbn [rename_formula];rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition returned (child:ArithmeticCapturedSourceApplication.child_cases) G a1 a2 body l e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))
 (src:derives G (shape (wx 7)a1 a2 body))(pin:derives G (Eq f0(wx 7)))
 (hh:history G v q q0 (p 2)(p 12)u F V (Succ l)z0 f0 a0)(cl:derives G (cursor (e 3)(e 4)(e 5)(e 6)(p 2)(Succ l)f0 a0)):
 derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 eapply (ArithmeticGuardedSourceChildTyping.select_full child G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K _ O E P0 HF HA).
 intros J g Q R q1 lift0 ar br0 aa bb LL HH prod A B ca av cb bv s dc du m place selected kids.
 destruct selected as [[[[[[[origin grade] raw] fr] price] scope] paid] branches];rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 lift m P0 mp ArithmeticParallelPassBounds.ready_rename;lift m HF hf ArithmeticSelectedSourceHistories.seen_ren;lift m HA ha ArithmeticSelectedSourceHistories.seen_ren.
 lift m src visible0 shape_ren;lift m cl clk ArithmeticGuardedJointCursor.cursor_ren.
 pose (journey:=ArithmeticCapturedApplicationOrigin.history_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hh);destruct journey as [sf sa sz cap].
 pose (given:=ArithmeticSourceBinderOffsets.beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o1).
 pose (from:=ArithmeticCapturedIntermediate.from_children _ _ _ _ _ place).
 pose (normal:=ArithmeticTypedSourceTransfer.auxiliary J _ Q ArithmeticNormalizedProgram.Normal [rn g (p 2);rn g (wx 7)] from (and_right _ _ _ (and_left _ _ _ given))).
 assert (nf0:derives J (nf Q (rn g(p 2))(rn g f0))) by (eapply ArithmeticFactTransport.transport;[|exact normal];repeat first [split|apply eq_reflexivity|exact (symmetry _ _ _ (m _ pin))|exact tt]).
 exact (ArithmeticFusedHigherJointVisible.at_digit J (rn g a1)(rn g a2)(rn g body)(rn g l)Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ren g q0)(rn g F)(rn g V)(rn g I)(rn g K)
 A B ca av cb bv s dc du R q1 lift0 ar br0 aa bb LL HH prod (Succ(rn g l))(rn g z0)(rn g f0)(rn g a0) o1 eq mp hf ha origin raw fr price scope paid branches place kids (eq_reflexivity _ _)nf0 (transitivity _ _ _ _ (m _ pin)visible0) sf sa sz cap clk grade).
Qed.
Theorem successor (child:ArithmeticCapturedSourceApplication.child_cases) G a1 a2 body l e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))
 (high:derives G (Eq (p 12)(Succ(Succ l))))(sel:derives G (Eq f(var Zero)))(src:derives G (shape (wx 7)a1 a2 body)):derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 assert (fn:derives G (lambda (wx 7))) by (eapply ArithmeticTypedShiftLambda.shape_equal;[apply symmetry;exact src|apply ArithmeticTypedEnvironment.lambda_intro]).
 eapply (ArithmeticFusedHigherJointSelected.literal G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K (Succ l) _ O E P0 HF HA high sel fn).
 intros J g z0 f0 a0 m sf sa sz pin cap clk;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 lift m P0 mp ArithmeticParallelPassBounds.ready_rename;lift m HF hf ArithmeticSelectedSourceHistories.seen_ren;lift m HA ha ArithmeticSelectedSourceHistories.seen_ren;lift m src visible0 shape_ren.
 eapply (returned child J (rn g a1)(rn g a2)(rn g body)(rn g l) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ren g q0)(rn g F)(rn g V)(rn g I)(rn g K)z0 f0 a0 o1 eq mp hf ha visible0 pin);
 [constructor;[exact sf|exact sa|exact sz|rewrite <-ArithmeticCapturedApplicationOrigin.reconvert;exact cap]|exact clk].
Qed.
Theorem application (child:ArithmeticCapturedSourceApplication.child_cases) G a1 a2 body e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))
 (high:derives G (Le two(p 12)))(sel:derives G (Eq f(var Zero)))(src:derives G (shape (wx 7)a1 a2 body)):derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 eapply (ArithmeticGuardedJointHistoryBudget.elapsed G two (p 12) _ high);intros J g m l eq;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 assert (grade:derives J (Eq (rn g(p 12))(Succ(Succ l)))).
 { eapply transitivity;[apply symmetry;exact eq|]. eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|].
   apply ArithmeticEquality.successor;eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticEquality.successor,ArithmeticAdditionOrder.left_zero]. }
 pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
 pose proof (m _ E) as em;cbn [rename_formula] in em;rewrite ArithmeticBinaryConstructors.binary_rename in em.
 lift m P0 mp ArithmeticParallelPassBounds.ready_rename;lift m HF hf ArithmeticSelectedSourceHistories.seen_ren;lift m HA ha ArithmeticSelectedSourceHistories.seen_ren;lift m src visible0 shape_ren.
 pose proof (m _ sel) as selected;cbn [rename_formula] in selected;rewrite ArithmeticArgumentPruning.unary_rename in selected.
 exact (successor child J (rn g a1)(rn g a2)(rn g body)l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ren g q0)(rn g F)(rn g V)(rn g I)(rn g K)o1 em mp hf ha grade selected visible0).
Qed.
End ArithmeticFusedHigherJointVisibleRule.
Print Assumptions ArithmeticFusedHigherJointVisibleRule.application.
