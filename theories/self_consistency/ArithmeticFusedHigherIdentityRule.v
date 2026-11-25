(** The original application endpoint when the lambda seen at the firing
    digit returns its parameter. The annotation and argument may change
    during the remaining history, whose length is arbitrary. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNumericConstructors
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticSourceLocations ArithmeticSourceBetaLeafCases
 ArithmeticSourceBetaCommonRoom ArithmeticSourceTypedEndpoint ArithmeticCapturedIntermediate ArithmeticCapturedSourceApplication ArithmeticCapturedApplicationOrigin ArithmeticSelectedSourceHistories
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticNeutralLiteralEndpoint ArithmeticCapturedIdentityTyping ArithmeticCapturedDependentApplication
 ArithmeticGuardedJointHistoryBudget ArithmeticGuardedSourceChildTyping ArithmeticFusedHigherSelectedSource.
Module ArithmeticFusedHigherIdentityRule.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation var:=(unary TVar). Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen. Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation history:=ArithmeticCapturedApplicationOrigin.history. Local Abbreviation one:=(Succ Zero).
Local Ltac lift m h name law:=pose proof (m _ h) as name;rewrite law in name.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let u:=constr:(and_right _ _ _ H) in get u].
Local Ltac near H:=first [get H|let u:=constr:(and_left _ _ _ H) in get u|let u:=constr:(and_right _ _ _ H) in near u].
Definition shape f dom:=Eq f (lam dom (var Zero)).
Lemma shape_ren f dom g:rename_formula g (shape f dom)=shape (rn g f)(rn g dom).
Proof. unfold shape;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Theorem returned (child:ArithmeticCapturedSourceApplication.child_cases) G dom e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))
 (hh:history G v q q0 (p 2)(p 12)u F V k0 z0 f0 a0)(id0:derives G (shape f0 dom)):derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 eapply (ArithmeticGuardedSourceChildTyping.select_full child G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K _ O E P0 HF HA).
 intros J g Q R q1 lift0 ar br0 aa bb LL HH prod A B ca av cb bv s dc du m place selected kids.
 destruct selected as [[[[[[[origin grade] raw] fr] price] scope] paid] branches];rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
 pose (base:=ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o1).
 pose (Z:=at_model(moved g b));pose (mz:=ArithmeticSourceBetaCommonRoom.target_model _ _ _ _ _ _ base).
 pose (current:=ArithmeticCapturedDependentApplication.smaller_up J Q Z _ _ _ _ _ _ _ _ _ (ArithmeticCapturedIntermediate.to_original _ _ _ _ _ place)kids).
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 lift m P0 mp ArithmeticParallelPassBounds.ready_rename;lift m HA ha ArithmeticSelectedSourceHistories.seen_ren;lift m id0 identity0 shape_ren.
 pose (square:=ArithmeticNeutralLiteralEndpoint.classifier J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ren g q0)(rn g V)(rn g K) A B ca av cb bv s dc du R q1 lift0 ar br0 aa bb LL HH prod o1 eq mp ha origin raw fr price scope paid branches ltac:(near current) ltac:(near current) ltac:(near current)).
 pose (journey:=ArithmeticCapturedApplicationOrigin.history_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hh);destruct journey as [sf sa sz cap].
 assert (frame0:derives J (frame (shr (rn g v)(ren g q)))) by (apply ArithmeticTypedSourceParallelContractum.shared_model;destruct o1 as [src guard last frame0 t0 c0];exact frame0).
 pose (frame1:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ mp).
 pose (zero_fact:=ArithmeticNumericConstructors.zero J _ _ (original_model _ _ mz)(and_left _ _ _ (capacities _ _ mz))).
 exact (ArithmeticCapturedIdentityTyping.captured J Z (syntax_bound Z)(syntax_table Z)(rn g v)(shr (rn g v)(ren g q))(ren g q0)(shr (rn g v)(ren g q0))(rn g(p 2))(rn g(p 3))(rn g u)(rn g F)(rn g V)(rn g k0)(rn g z0)(rn g f0)(rn g a0)(rn g dom) Zero (rn g(p 12))aa bb(rn g z)ca cb(rn g(p 13)) mz (original_model _ _ mz)zero_fact frame0 frame1 frame1 identity0 cap grade current square).
Qed.
Definition successor (child:ArithmeticCapturedSourceApplication.child_cases) G dom l e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))
 (pos:derives G (Eq (p 12)(Succ l)))(sel:derives G (Eq f(var Zero)))(src:derives G (shape (wx 7)dom)):derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 assert (fn:derives G (lambda (wx 7))) by (eapply ArithmeticTypedShiftLambda.shape_equal;[apply symmetry;exact src|apply ArithmeticTypedEnvironment.lambda_intro]).
 eapply (ArithmeticFusedHigherSelectedSource.literal G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K l _ O E P0 HF HA pos sel fn).
 intros J g z0 f0 a0 m sf sa sz pin cap;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
 pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 lift m P0 mp ArithmeticParallelPassBounds.ready_rename;lift m HF hf ArithmeticSelectedSourceHistories.seen_ren;lift m HA ha ArithmeticSelectedSourceHistories.seen_ren;lift m src identity0 shape_ren.
 eapply (returned child J (rn g dom) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ren g q0)(rn g F)(rn g V)(rn g I)(rn g K)(rn g l)z0 f0 a0 o1 eq mp hf ha);
 [constructor;[exact sf|exact sa|exact sz|rewrite <-ArithmeticCapturedApplicationOrigin.reconvert;exact cap]|exact (transitivity _ _ _ _ pin identity0)].
Qed.
Theorem application (child:ArithmeticCapturedSourceApplication.child_cases) G dom e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7)f(wx 7)(p 12)F I))(HA:derives G (seen v q0 (p 2)(wa 7)arg(wx 7)(p 12)V K))
 (pos:derives G (Le one(p 12)))(sel:derives G (Eq f(var Zero)))(src:derives G (shape (wx 7)dom)):derives G (endpt (at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 eapply (ArithmeticGuardedJointHistoryBudget.elapsed G one (p 12) _ pos);intros J g m l eq;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 assert (grade:derives J (Eq (rn g(p 12))(Succ l))).
 { eapply transitivity;[apply symmetry;exact eq|]. eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticEquality.successor,ArithmeticAdditionOrder.left_zero]. }
 pose (o1:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O).
 pose proof (m _ E) as em;cbn [rename_formula] in em;rewrite ArithmeticBinaryConstructors.binary_rename in em.
 lift m P0 mp ArithmeticParallelPassBounds.ready_rename;lift m HF hf ArithmeticSelectedSourceHistories.seen_ren;lift m HA ha ArithmeticSelectedSourceHistories.seen_ren;lift m src identity0 shape_ren.
 pose proof (m _ sel) as selected;cbn [rename_formula] in selected;rewrite ArithmeticArgumentPruning.unary_rename in selected.
 exact (successor child J (rn g dom)l _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ren g q0)(rn g F)(rn g V)(rn g I)(rn g K)o1 em mp hf ha grade selected identity0).
Qed.
End ArithmeticFusedHigherIdentityRule.
Print Assumptions ArithmeticFusedHigherIdentityRule.application.
