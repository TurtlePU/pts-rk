(** Reduce the comparison of a joint substitution history to the next
    exact pair of operand digits. The auxiliary history is one round
    shorter and starts at the literal substitution of the new operands. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticParallelPassObservation ArithmeticProjectedRawInput ArithmeticNormalHistorySyntax
 ArithmeticGuardedSubstitutionSweep ArithmeticGuardedGreedyTail.
Module ArithmeticGuardedJointTail.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation rn:=rename_term.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Theorem advance G N p q s left right W R V T n b c x y t a t1 u v k L K (mn:derives G (conditions N))(mp:derives G (frame p))
 (mq:derives G (frame q))(ms:derives G (frame s))(ml:derives G (frame left))(mr:derives G (frame right))
 (mw:derives G (ArithmeticCheckerFacts.model W R (Succ W)))(mv:derives G (ArithmeticCheckerFacts.model V T (Succ V)))
 (sub0:derives G (raw W R b x t))(sub1:derives G (raw V T c y a))
 (eb:derives G (obs p (Succ n)b c))(ex:derives G (actual q n x y))(et:derives G (obs s n t t1))
 (sb:sc G (Succ n)b)(sx:sc G n x)(st:sc G n t)(sa:sc G n a)
 (shorter:derives G (hist (left 0)(left 5)n a u k L))(given:derives G (hist (right 0)(right 5)n t1 v k K))
 (normal:derives G (nf N n u)):derives G (Eq u v).
Proof.
 eapply (ArithmeticGuardedSubstitutionSweep.supply G p q W R V T n b c x y t a _ mp mq mw mv eb ex sub0 sub1 sb sx).
 intros J f move A P H ma mh edge. pose proof (move _ mn) as n0;rewrite conditions_rename in n0.
 pose proof (move _ ms) as m0;rewrite frame_rename in m0. pose proof (move _ ml) as m1;rewrite frame_rename in m1. pose proof (move _ mr) as m2;rewrite frame_rename in m2.
 pose proof (move _ shorter) as l;rewrite ArithmeticNormalHistorySyntax.history_rename in l. pose proof (move _ given) as r;rewrite ArithmeticNormalHistorySyntax.history_rename in r.
 pose proof (move _ normal) as end0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in end0. pose proof (move _ et) as step;rewrite obs_rename in step.
 exact (ArithmeticGuardedGreedyTail.follow J _ (ren f s)(ren f left)(ren f right) _ _ _ _ _ _ _ _ _ _ _ _ _
 n0 m0 m1 m2 ma mh (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move st)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sa) edge step l r end0).
Qed.
End ArithmeticGuardedJointTail.
Print Assumptions ArithmeticGuardedJointTail.advance.
