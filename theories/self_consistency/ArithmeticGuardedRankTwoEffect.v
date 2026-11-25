(** Once two developed operands have stabilized, a rank-two application
    can consume the present greedy step and its genuine remaining suffix.
    A neutral head is already stable. A lambda spends one worker grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticNormalViews
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal
 ArithmeticFusedReturnedApplication ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticLambdaWorkerProfile
 ArithmeticFusedOuterPassEffect ArithmeticGuardedSweepStability ArithmeticGuardedRankTwoSweep
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGuardedRankTwoEffect.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ap K r n F U v:=(ArithmeticHereditaryFacts.fact (worker_table K)(Succ(worker_bound K)) ArithmeticHereditaryProgram.Apply [r;n;F;U;v]).
Local Abbreviation lam:=(binary TLam). Local Abbreviation two:=(Succ(Succ Zero)). Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation beta:=ArithmeticParallelPassViewSyntax.beta. Local Abbreviation effect:=ArithmeticParallelPassViewSyntax.effect.
Local Ltac moved h src name law:=pose proof (h _ src) as name;rewrite law in name.
Definition returned G K p n F U v x z r k (mk:derives G (conditions K))(mp:derives G (frm p))(fn:derives G (nf K n F))(un:derives G (nf K n U))
 (w:derives G (ap K two n F U v))(ef:derives G (beta p F U x))(positive:derives G (Eq r (Succ k)))(h:derives G (prefix (p 0)(p 5)n x z r)):
 derives G (Eq z v).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact ef];unfold ArithmeticQuantifierBlocks.raise.
 pose (f:=fun i=>2+i). match goal with |-derives (?A::?J) _=>pose (move:=ArithmeticFusedZeroFrameWitnesses.raised 2 (ArithmeticParallelPassViewSyntax.radius p) G A);pose (local:=(A::J));pose (data:=here J A) end.
 moved move mk mk1 conditions_rename;moved move mp mp1 ArithmeticParallelPassObservation.frame_rename;
 moved move fn fn1 ArithmeticHereditaryNormalSyntax.normal_rename;moved move un un1 ArithmeticHereditaryNormalSyntax.normal_rename;
 moved move w w1 ArithmeticHereditaryFacts.fact_rename;moved move h h1 ArithmeticLambdaWorkerProfile.prefix_rename.
 pose (K1:=rename_parameters f K). pose (eq:=and_left _ _ _ data).
 assert (op:derives local (nf K1 (rn f n)(lam (Var 1)(Var 0)))).
 { eapply ArithmeticFactTransport.transport;[|exact fn1];repeat first [split|apply eq_reflexivity|exact eq|exact tt]. }
 assert (run:derives local (ap K1 two (rn f n)(lam (Var 1)(Var 0))(rn f U)(rn f v))).
 { eapply ArithmeticFactTransport.transport;[|exact w1];repeat first [split|apply eq_reflexivity|exact eq|exact tt]. }
 pose (children:=ArithmeticNormalViews.node_children _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ (rn f n)(Var 1)(Var 0)(normal_model _ _ mk1) op).
 eapply (ArithmeticGuardedRankTwoSweep.contractum _ K1 (ren f p)(rn f n)(Var 0)(rn f U)(rn f v)(rn f z)(rn f r)(rn f k)(rn f x));
 [exact mk1|exact mp1|exact (and_right _ _ _ children)|exact un1|eapply ArithmeticFusedReturnedApplication.application;[exact mk1|exact run]|
 exact (move _ positive)|exact (and_right _ _ _ data)|exact h1].
Defined.
Definition conclude G K p n F U v x z r k (mk:derives G (conditions K))(mp:derives G (frm p))(fn:derives G (nf K n F))(un:derives G (nf K n U))
 (w:derives G (ap K two n F U v))(ef:derives G (effect p F U x))(positive:derives G (Eq r (Succ k)))(h:derives G (prefix (p 0)(p 5)n x z r)):
 derives G (Eq z v).
Proof.
 eapply or_elim;[exact ef| |].
 - eapply ArithmeticGuardedSweepStability.pinned;[apply under;exact mk|apply under;exact mp|apply under;exact (ArithmeticHereditaryNormal.apply_normal _ _ _ _ _ _ _ mk w fn un)| |apply under;exact h].
   eapply transitivity;[eapply and_right;apply here|apply symmetry;eapply ArithmeticFusedOuterPassEffect.neutral;[apply under;exact mk|apply under;exact fn|eapply and_left;apply here|apply under;exact w]].
 - eapply returned;[apply under;exact mk|apply under;exact mp|apply under;exact fn|apply under;exact un|apply under;exact w|apply here|apply under;exact positive|apply under;exact h].
Defined.
End ArithmeticGuardedRankTwoEffect.
Print Assumptions ArithmeticGuardedRankTwoEffect.conclude.
