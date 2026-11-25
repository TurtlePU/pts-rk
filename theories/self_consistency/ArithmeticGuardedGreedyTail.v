(** A single optional step can be taken before a normalizing greedy tail.
    Its source may instead take the recorded greedy step and finish the
    same number of rounds in an independent table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticParallelPassObservation ArithmeticProjectedRawInput ArithmeticNormalHistorySyntax
 ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopment ArithmeticGuardedSweepAbsorption ArithmeticGuardedObservedHistories.
Module ArithmeticGuardedGreedyTail.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation rn:=rename_term.
Local Abbreviation super:=ArithmeticSuperdevelopment.model. Local Abbreviation edge:=ArithmeticWorkerBodyParallelProgram.pass. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Theorem follow G N p q s C R V H n t a b u v len L K
 (mn:derives G (conditions N))(mp:derives G (frame p))(mq:derives G (frame q))(ms:derives G (frame s))
 (mc:derives G (ArithmeticCheckerFacts.model C R (Succ C)))(mh:derives G (super V R (Succ C) H))
 (st:sc G n t)(sa:sc G n a)(first:derives G (edge V H n t a))(actual:derives G (obs p n t b))
 (left:derives G (hist (q 0)(q 5)n a u len L))(right:derives G (hist (s 0)(s 5)n b v len K))(normal:derives G (nf N n u)):derives G (Eq u v).
Proof.
 eapply (ArithmeticGuardedSweepAbsorption.triangle G p V C R H n t a b _ mc mh mp st first actual).
 intros J f move A T D mt md after;pose proof (move _ mn) as m0;rewrite conditions_rename in m0.
 pose proof (move _ mq) as m1;rewrite frame_rename in m1. pose proof (move _ ms) as m2;rewrite frame_rename in m2.
 pose proof (move _ left) as l0;rewrite ArithmeticNormalHistorySyntax.history_rename in l0. pose proof (move _ right) as r0;rewrite ArithmeticNormalHistorySyntax.history_rename in r0.
 pose proof (move _ normal) as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf0.
 eapply (ArithmeticGuardedObservedHistories.normal J _ (ren f q)(ren f s));[exact m0|exact m1|exact m2|exact mt|exact md|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sa)|exact after|exact l0|exact r0|exact nf0].
Qed.
End ArithmeticGuardedGreedyTail.
Print Assumptions ArithmeticGuardedGreedyTail.follow.
