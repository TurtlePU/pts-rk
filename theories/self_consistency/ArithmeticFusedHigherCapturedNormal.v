(** A normal terminal digit also closes an immediate captured return with
    no residual sweep. The original codomain readback stays independent. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram
 ArithmeticFusedHigherObserved ArithmeticFusedHigherCompletedHistory ArithmeticFusedHigherCaptured ArithmeticFusedHigherRankTwoHistory ArithmeticFusedHigherRankTwoReturn ArithmeticFusedHigherReturnCost ArithmeticSourceBinderOffsets
 ArithmeticFusedOuterSourceSelect ArithmeticTypedSourceTransfer ArithmeticSourceTypedEndpoint ArithmeticGreedyReturningApplication ArithmeticApplicationResidualCases
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticNeutralClassifierReadback.
Module ArithmeticFusedHigherCapturedNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation lam:=(binary TLam).
Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted. Local Abbreviation beta:=ArithmeticParallelPassViewSyntax.beta. Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room. Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work.
Local Abbreviation rhs P n U t u x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)n U t u x h).
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition terminal G P N q qf qu n D A U a av t C c v seen z r F V k raw f y h
 (mp:derives G (conditions P))(fund:derives G (room N v))(bs:derives G (Le (syntax_bound P) v))(bn:derives G (Le (normal_bound P) v))
 (source:derives G (arg P n D U A a av))(grade:derives G (Le av one))(rows:derives G (work true P n D A t C c))(mq:derives G (frm q))
 (capture:derives G (cap q qf qu n r seen F V k raw f U))(head:derives G (Eq f (lam A t)))(fixed:derives G (nf N n seen))
 (classifier:derives G (rhs P n U C z y h)):derives G (typed N n D seen z c).
Proof.
 pose (up:=ArithmeticFusedHigherRankTwoHistory.covers G P N v mp fund bs bn).
 pose (lift:=fun d x (h0:derives G (nf P d x))=>ArithmeticTypedSourceTransfer.auxiliary G P N ArithmeticNormalizedProgram.Normal [d;x] up h0).
 pose (mn:=and_left _ _ _ fund). pose (nu:=lift n U (and_right _ _ _ (and_left _ _ _ source))).
 pose (nt:=lift (Succ n)t (and_left _ _ _ (and_right _ _ _ rows))). pose (nc:=lift (Succ n)C (and_right _ _ _ (and_left _ _ _ rows))).
 eapply ArithmeticFusedHigherObserved.align;[exact mn| | |exact (ArithmeticFusedHigherRankTwoReturn.run G P N n D A U a av t C c v mp fund bs bn source grade rows)].
 - eapply (ArithmeticFusedHigherCompletedHistory.observed G N q n U t raw seen k).
   unfold ArithmeticFusedHigherCompletedHistory.rows;apply and_intro;[exact mn|apply and_intro;[exact mq|apply and_intro;[exact nu|apply and_intro;[exact nt|apply and_intro;[exact fixed|apply and_intro]]]]].
   + eapply ArithmeticFusedHigherCaptured.literal;[exact head|field capture].
   + field capture.
 - eapply ArithmeticFusedHigherObserved.checker;[exact mp|exact mn|exact nu|exact nc|exact classifier].
Defined.
End ArithmeticFusedHigherCapturedNormal.
Print Assumptions ArithmeticFusedHigherCapturedNormal.terminal.
