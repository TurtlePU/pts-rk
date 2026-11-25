(** An actual captured return of outer grade at most two has zero or one
    remaining sweeps. A normal ordinary substitution of its terminal
    operands identifies the subject digit in both cases. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticMaximumFunctionality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax ArithmeticApplicationResidualCases ArithmeticGreedyReturningApplication ArithmeticGradedSourceRemainder ArithmeticSubstitutionCrossModel
 ArithmeticFactTransport ArithmeticProjectedRawInput ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticGuardedSubstitutionSweep ArithmeticGuardedCapturedUnit.
Module ArithmeticGuardedShortCapture.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture. Local Abbreviation lam:=(binary TLam).
Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one). Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Definition split G k r (budget:derives G (Le r two))(idx:derives G (Le (Succ k) r)):derives G (Or (Eq k Zero)(Eq k one)).
Proof.
 pose proof (ArithmeticDiscreteOrder.reflects G k one (transitive _ _ _ _ idx budget)) as le.
 eapply or_elim;[apply (ArithmeticDiscreteOrder.compare G k Zero)|apply or_left|apply or_right].
 - eapply ArithmeticMaximumFunctionality.antisymmetric;[apply here|apply zero].
 - eapply ArithmeticMaximumFunctionality.antisymmetric;[apply under;exact le|apply here].
Defined.
Definition end_raw G p q s W R n r z F U k x f a A B v (mp:derives G (frame p))(m:derives G (model W R (Succ W)))
 (run:derives G (cap p q s n r z F U k x f a))(k0:derives G (Eq k Zero))(head:derives G (Eq F(lam A B)))(alt:derives G (raw W R B U v)):derives G (Eq v z).
Proof.
 pose (path:=and_right _ _ _ (and_right _ _ _ run));pose (ops:=and_right _ _ _ path).
 pose (ef:=ArithmeticGradedSourceRemainder.ends _ _ _ _ _ _ _ k0 (and_left _ _ _ ops));pose (ea:=ArithmeticGradedSourceRemainder.ends _ _ _ _ _ _ _ k0 (and_right _ _ _ ops)).
 pose (ez:=ArithmeticGradedSourceRemainder.ends _ _ _ _ _ _ _ k0 (and_left _ _ _ path)).
 eapply (ArithmeticGreedyReturningApplication.open_beta G p f a x);[eapply and_left;eapply and_right;exact run|].
 intros J g ann b move eq sub. pose proof (move _ head) as hf;cbn [rename_formula] in hf;rewrite binary_rename in hf.
 pose (same:=binary_second _ TLam _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ eq)(transitivity _ _ _ _ (move _ ef) hf))).
 pose proof (move _ alt) as al;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in al.
 pose proof (move _ mp) as pm;rewrite frame_rename in pm;pose proof (move _ m) as rm;rewrite model_rename in rm.
 eapply (ArithmeticSubstitutionCrossModel.unique J (rn g W)(rn g R)(rn g(p 2))(rn g(p 1)) Zero (rn g U)(rn g B));[exact rm|eapply and_left;exact pm|exact al|].
 eapply ArithmeticFactTransport.transport;[|exact sub];repeat first [split|apply eq_reflexivity|exact same|exact (move _ ea)|exact (move _ ez)|exact tt].
Defined.
Definition widen G X n t (a:sc G n t):sc (X::G)n t.
Proof. destruct a as [W [R [m e]]];exists W,R;split;apply under;assumption. Defined.
Theorem agree G N p q s W R n r z F U k x f a A B v
 (mp:derives G (frame p))(mq:derives G (frame q))(ms:derives G (frame s))(mn:derives G (conditions N))
 (m:derives G (model W R (Succ W)))(run:derives G (cap p q s n r z F U k x f a))(budget:derives G (Le r two))
 (head:derives G (Eq F(lam A B)))(after:derives G (raw W R B U v))(normal:derives G (nf N n v))
 (sf:sc G n f)(sa:sc G n a)(sx:sc G n x):derives G (Eq v z).
Proof.
 eapply or_elim;[exact (split G k r budget (and_left _ _ _ run))| |].
 - eapply (end_raw _ p q s W R n r z F U k x f a A B);first [apply here|apply under;assumption].
 - eapply (ArithmeticGuardedCapturedUnit.one _ N p q s W R n r z F U k x f a A B);first [apply here|apply under;assumption|apply widen;assumption].
Qed.
End ArithmeticGuardedShortCapture.
Print Assumptions ArithmeticGuardedShortCapture.agree.
