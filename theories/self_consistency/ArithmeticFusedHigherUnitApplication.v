(** The last sweep of a returning application may expose its function
    lambda only after reducing that function. Recover the literal checker
    substitution on the two computed operands in this same sweep. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTypedShiftLambda ArithmeticTypedEnvironment ArithmeticTypedEnvironmentSyntax
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeAgreement ArithmeticParallelPassNodeView ArithmeticParallelPassFunctionality
 ArithmeticParallelPassEffect ArithmeticGreedyReturningApplication ArithmeticFactTransport ArithmeticApplicationResidualCases ArithmeticGuardedUnitHistory.
Module ArithmeticFusedHigherUnitApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Definition fire G p V W z A b (shape:derives G (Eq V (lam A b)))(step:derives G (effect p V W z)):derives G (contracted p b W z).
Proof.
 eapply or_elim;[exact step| |].
 - apply false_elim;eapply imp_elim;[eapply and_left;apply here|].
   eapply ArithmeticTypedShiftLambda.shape_equal;[apply under,symmetry;exact shape|apply ArithmeticTypedEnvironment.lambda_intro].
 - eapply ArithmeticGreedyReturningApplication.open_beta;[apply here|].
   intros J g ann body move computed result;rewrite contracted_rename.
   pose proof (move _ (under _ _ _ shape)) as hd;cbn [rename_formula] in hd;rewrite ArithmeticBinaryConstructors.binary_rename in hd.
   pose (same:=ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ computed) hd)).
   eapply ArithmeticFactTransport.transport;[|exact result];repeat first [split|apply eq_reflexivity|exact same|exact tt].
Defined.
Theorem sweep G p s h n a w z V W A b (mp:derives G (frame p))(ms:derives G (frame s))(mh:derives G (frame h))
 (whole:derives G (obs p n (app a w) z))(operator:derives G (obs s n a V))(operand:derives G (obs h n w W))
 (head:derives G (Eq V (lam A b))):derives G (contracted p b W z).
Proof.
 eapply (ArithmeticParallelPassNodeAgreement.open_view G p ArithmeticBinaryConstructors.AppNode n a w z);
 [eapply ArithmeticParallelPassNodeView.node;[exact mp|exact whole]|].
 intros J f move X Y details;rewrite contracted_rename.
 pose proof (move _ mp) as pm;rewrite frame_rename in pm;pose proof (move _ ms) as sm;rewrite frame_rename in sm;
 pose proof (move _ mh) as hm;rewrite frame_rename in hm.
 pose proof (move _ operator) as op;rewrite obs_rename in op;pose proof (move _ operand) as oa;rewrite obs_rename in oa.
 pose proof (move _ head) as hd;cbn [rename_formula] in hd;rewrite ArithmeticBinaryConstructors.binary_rename in hd.
 pose (eqx:=ArithmeticParallelPassFunctionality.observed J _ _ _ _ _ _ pm sm (and_left _ _ _ details) op).
 pose (eqy:=ArithmeticParallelPassFunctionality.observed J _ _ _ _ _ _ pm hm (and_left _ _ _ (and_right _ _ _ details)) oa).
 eapply fire;[exact hd|eapply ArithmeticParallelPassEffect.transport;[exact eqx|exact eqy|exact (and_right _ _ _ (and_right _ _ _ details))]].
Qed.
Theorem captured G p q s h n r z F V k x f a w W A b (mp:derives G (frame p))(ms:derives G (frame s))(mh:derives G (frame h))
 (run:derives G (cap p q s n r z F V k x f a))(unit:derives G (Eq k (Succ Zero)))(raw_head:derives G (Eq x (app a w)))
 (operand:derives G (obs h n w W))(head:derives G (Eq V (lam A b))):derives G (contracted p b W z).
Proof.
 pose (path:=and_right _ _ _ (and_right _ _ _ run)).
 eapply (sweep G p s h n a w);[exact mp|exact ms|exact mh| | |exact operand|exact head].
 - eapply ArithmeticParallelPassNodeAgreement.input;[exact raw_head|apply or_right;eapply ArithmeticGuardedUnitHistory.named;[exact unit|exact (and_left _ _ _ path)]].
 - apply or_right;eapply ArithmeticGuardedUnitHistory.named;[exact unit|exact (and_right _ _ _ (and_right _ _ _ path))].
Qed.
End ArithmeticFusedHigherUnitApplication.
Print Assumptions ArithmeticFusedHigherUnitApplication.captured.
