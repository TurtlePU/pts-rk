(** At an actual captured beta edge, join the returning body history to the
    independently recorded original codomain substitution and readback. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram
 ArithmeticFusedHigherObserved ArithmeticFusedHigherRankTwoHistory ArithmeticFusedHigherRankTwoReturn ArithmeticFusedHigherReturnCost ArithmeticSourceBinderOffsets
 ArithmeticFusedOuterSourceSelect ArithmeticTypedSourceTransfer ArithmeticSourceTypedEndpoint ArithmeticGreedyReturningApplication ArithmeticApplicationResidualCases
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticNeutralClassifierReadback.
Module ArithmeticFusedHigherCaptured.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation lam:=(binary TLam).
Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted. Local Abbreviation beta:=ArithmeticParallelPassViewSyntax.beta. Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room. Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work.
Local Abbreviation rhs P n U t u x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)n U t u x h).
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition literal G q f U raw A t (head:derives G (Eq f (lam A t)))(edge:derives G (beta q f U raw)):derives G (sub q t U raw).
Proof.
 eapply ArithmeticGreedyReturningApplication.open_beta;[exact edge|];intros J g A0 b move shape row;rewrite ArithmeticParallelPassViewSyntax.contracted_rename.
 pose proof (move _ head) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose (b0:=ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ shape)e)).
 eapply ArithmeticFactTransport.transport;[|exact row];repeat first [split|apply eq_reflexivity|exact b0|exact tt].
Defined.
Definition run G P N q qf qu n D A U a av t C c v seen z r F V k i raw f y h
 (mp:derives G (conditions P))(fund:derives G (room N v))(bs:derives G (Le (syntax_bound P) v))(bn:derives G (Le (normal_bound P) v))
 (source:derives G (arg P n D U A a av))(grade:derives G (Le av one))(rows:derives G (work true P n D A t C c))(mq:derives G (frm q))
 (capture:derives G (cap q qf qu n r seen F V k raw f U))(head:derives G (Eq f (lam A t)))(pos:derives G (Eq k (Succ i)))
 (classifier:derives G (rhs P n U C z y h)):derives G (typed N n D seen z c).
Proof.
 pose (up:=ArithmeticFusedHigherRankTwoHistory.covers G P N v mp fund bs bn).
 pose (lift:=fun d x (h0:derives G (nf P d x))=>ArithmeticTypedSourceTransfer.auxiliary G P N ArithmeticNormalizedProgram.Normal [d;x] up h0).
 pose (mn:=and_left _ _ _ fund). pose (nu:=lift n U (and_right _ _ _ (and_left _ _ _ source))).
 pose (nt:=lift (Succ n)t (and_left _ _ _ (and_right _ _ _ rows))). pose (nc:=lift (Succ n)C (and_right _ _ _ (and_left _ _ _ rows))).
 eapply ArithmeticFusedHigherObserved.align;[exact mn| | |exact (ArithmeticFusedHigherRankTwoReturn.run G P N n D A U a av t C c v mp fund bs bn source grade rows)].
 - eapply (ArithmeticFusedHigherObserved.forward G N q n U t seen raw k i);[exact mn|exact mq|exact nu|exact nt| |exact pos|field capture].
   eapply literal;[exact head|field capture].
 - eapply ArithmeticFusedHigherObserved.checker;[exact mp|exact mn|exact nu|exact nc|exact classifier].
Defined.
End ArithmeticFusedHigherCaptured.
Print Assumptions ArithmeticFusedHigherCaptured.run.
