(** When one sweep remains after an observed beta firing, the lambda body,
    argument, and raw contractum each have an actual one-round observation.
    If substituting the two terminal operands is normal, the observed result
    is exactly that normal substitution, even for non-normal firing operands. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticParallelPassNodeAgreement
 ArithmeticParallelPassNodeView ArithmeticGreedyReturningApplication ArithmeticParallelPassViewSyntax ArithmeticApplicationResidualCases
 ArithmeticRankOneApplicationCases ArithmeticCapturedBetaEndpoint ArithmeticProjectedRawInput ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticGuardedUnitHistory ArithmeticGuardedSubstitutionSweep.
Module ArithmeticGuardedCapturedUnit.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation lam:=(binary TLam). Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation rn:=rename_term. Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Definition body G p n f F a b c d (m:derives G (frame p))(edge:derives G (obs p n f F))(old:derives G (Eq f(lam a b)))(last:derives G (Eq F(lam c d))):
 derives G (obs p (Succ n)b d).
Proof.
 eapply (ArithmeticParallelPassNodeAgreement.open_view G p LamNode n a b F);[eapply ArithmeticParallelPassNodeView.node;[exact m|eapply ArithmeticParallelPassNodeAgreement.input;[exact old|exact edge]]|].
 intros J g move A B view;rewrite obs_rename.
 pose proof (move _ last) as eq;cbn [rename_formula] in eq;rewrite binary_rename in eq.
 eapply ArithmeticGreedyReturningApplication.output;[eapply binary_second;eapply transitivity;[apply symmetry;exact (and_right _ _ _ (and_right _ _ _ view))|exact eq]|exact (and_left _ _ _ (and_right _ _ _ view))].
Defined.
Local Ltac component h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in component a].
Theorem one G N p q s W R n r z F U k x f a A B v
 (mp:derives G (frame p))(mq:derives G (frame q))(ms:derives G (frame s))(mn:derives G (conditions N))
 (m:derives G (ArithmeticCheckerFacts.model W R (Succ W)))(run:derives G (cap p q s n r z F U k x f a))(unit:derives G (Eq k (Succ Zero)))
 (head:derives G (Eq F(lam A B)))(after:derives G (raw W R B U v))(normal:derives G (nf N n v))
 (sf:sc G n f)(sa:sc G n a)(sx:sc G n x):derives G (Eq v z).
Proof.
 pose (path:=and_right _ _ _ (and_right _ _ _ run)).
 pose (ex:=ArithmeticGuardedUnitHistory.named G p n x z k unit (and_left _ _ _ path)).
 pose (ops:=and_right _ _ _ path).
 pose (ef:=ArithmeticGuardedUnitHistory.named G q n f F k unit (and_left _ _ _ ops)).
 pose (ea:=ArithmeticGuardedUnitHistory.named G s n a U k unit (and_right _ _ _ ops)).
 eapply (ArithmeticGreedyReturningApplication.open_beta G p f a x);[component run|].
 intros J g ann b move old sub;pose proof (move _ mp) as m0;rewrite frame_rename in m0.
 pose proof (move _ mq) as m1;rewrite frame_rename in m1. pose proof (move _ ms) as m2;rewrite frame_rename in m2.
 pose proof (move _ head) as new;cbn [rename_formula] in new;rewrite binary_rename in new.
 pose proof (move _ ef) as p1;rewrite actual_rename in p1. pose proof (body _ (ren g q) _ _ _ _ _ _ _ m1 (or_right _ _ _ p1) old new) as eb.
 pose proof (move _ ea) as e2;rewrite actual_rename in e2. pose proof (move _ ex) as e0;rewrite actual_rename in e0.
 pose proof (move _ m) as mm;rewrite ArithmeticCheckerFacts.model_rename in mm. pose proof (move _ after) as s1;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in s1.
 pose proof (move _ mn) as n1;rewrite conditions_rename in n1. pose proof (move _ normal) as nz;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nz.
 eapply (ArithmeticGuardedSubstitutionSweep.absorb J _ (ren g q)(ren g s)(ren g p));[exact m1|exact m2|exact m0|exact (and_left _ _ _ m0)|exact mm|exact eb|exact e2|apply or_right;exact e0|exact sub|exact s1|
 eapply ArithmeticCapturedBetaEndpoint.body_scope;[exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sf)|exact old]|
 exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sa)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sx)|exact n1|exact nz].
Qed.
End ArithmeticGuardedCapturedUnit.
Print Assumptions ArithmeticGuardedCapturedUnit.one.
