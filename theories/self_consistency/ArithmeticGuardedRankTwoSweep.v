(** On a normalized lambda and argument, an accepting rank-two Apply
    settles every greedy history of length at least two. The first edge
    uses original substitution. The second agrees with the inner rank-one
    replacement, whose normal result fixes the rest of the history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticAdditionOrder ArithmeticBinaryConstructors
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticNormalViews
 ArithmeticTypedSourceSubstitutionExposure ArithmeticTypedDestinationCarriers ArithmeticTypedEnvironmentSyntax ArithmeticFusedReturnedApplication
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticLambdaWorkerProfile ArithmeticTypedSourceParallelContractum
 ArithmeticGuardedSweepStability ArithmeticGuardedSweepRemainder ArithmeticGuardedSweepSingleton ArithmeticFusedOuterPassSingleFrame ArithmeticFusedOuterPassSingle
 ArithmeticNormalHistorySyntax ArithmeticWorkerBodyParallelRoot ArithmeticGuardedArgumentEndpoint.
Module ArithmeticGuardedRankTwoSweep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation work:=ArithmeticFusedOuterPassSingleFrame.work.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation run:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation one:=(Succ Zero). Local Abbreviation two:=(Succ one). Local Abbreviation lam:=(binary TLam).
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation root:=ArithmeticWorkerBodyParallelRoot.root.
Local Ltac moved h src name law:=pose proof (h _ src) as name;rewrite law in name.
Definition contractum G K q n t U v z r k x (mk:derives G (conditions K))(mq:derives G (frm q))(tb:derives G (nf K (Succ n)t))(nu:derives G (nf K n U))
 (row:derives G (work K ArithmeticHereditaryProgram.SubstituteForm [one;Zero;n;t;U;v])) (pos:derives G (Eq r (Succ k)))(raw:derives G (sub q t U x))(tail0:derives G (prefix (q 0)(q 5)n x z r)):
 derives G (Eq z v).
Proof.
 eapply (ArithmeticGuardedSweepSingleton.choose G K n t U);[exact mk|exact tb|exact nu|].
 intros J f move P I s sy wk. pose (mp:=and_left _ _ _ s). pose (id:=and_left _ _ _ (and_right _ _ _ s)).
 moved move mk km conditions_rename. moved move mq qm ArithmeticParallelPassObservation.frame_rename.
 moved move raw raw0 ArithmeticParallelPassViewSyntax.contracted_rename. moved move tail0 tail1 ArithmeticLambdaWorkerProfile.prefix_rename. moved move nu un ArithmeticHereditaryNormalSyntax.normal_rename.
 pose proof (move _ row) as r0;unfold work in r0;rewrite ArithmeticHereditaryFacts.fact_rename in r0;cbn [map rename_term] in r0.
 pose (sf:=ArithmeticTypedDestinationCarriers.worker J (rename_parameters f K) P ArithmeticHereditaryProgram.SubstituteForm
  [one;Zero;rn f n;rn f t;rn f U;rn f v] km mp sy wk r0).
 pose (w:=ArithmeticTypedSourceSubstitutionExposure.replace _ _ _ _ _ _ _ _ _ _ _ (original_model _ _ mp)(worker_model _ _ mp) id sf).
 pose (nv:=ArithmeticHereditaryNormal.substitute_normal J (rename_parameters f K) one Zero (rn f n)(rn f t)(rn f U)(rn f v) km r0 un).
 eapply (ArithmeticGuardedSweepStability.contractum J P P (rename_parameters f K)(ren f q)(rn f n)I(rn f U)(rn f t)(rn f x)(rn f v)(rn f z)(rn f r)(rn f k));
 [exact s|exact mp|exact km|exact qm|exact w| |exact raw0|exact (move _ pos)|exact tail1].
 eapply ArithmeticFactTransport.transport;[|exact nv];split;[apply ArithmeticAdditionOrder.left_zero|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition identify G K q n t U v z r k L (mk:derives G (conditions K))(mq:derives G (frm q))(tb:derives G (nf K (Succ n)t))(nu:derives G (nf K n U))
 (row:derives G (work K ArithmeticHereditaryProgram.SubstituteForm [one;Zero;n;t;U;v])) (pos:derives G (Eq r (Succ k)))(obs:derives G (run q n t U L r z)):
 derives G (Eq z v).
Proof.
 eapply ArithmeticGuardedArgumentEndpoint.open_next;[exact obs|];intros J f x move data.
 moved move mk km conditions_rename;moved move mq qm ArithmeticParallelPassObservation.frame_rename;
 moved move tb bt ArithmeticHereditaryNormalSyntax.normal_rename;moved move nu un ArithmeticHereditaryNormalSyntax.normal_rename.
 pose proof (move _ row) as r0;unfold work in r0;rewrite ArithmeticHereditaryFacts.fact_rename in r0;cbn [map rename_term] in r0.
 eapply (contractum J (rename_parameters f K)(ren f q)(rn f n)(rn f t)(rn f U)(rn f v)(rn f z)(rn f r)(rn f k)x);
 [exact km|exact qm|exact bt|exact un|exact r0|exact (move _ pos)|eapply and_left;eapply and_right;exact data|do 2 eapply and_right;exact data].
Defined.
Definition application G K q n a t U v z r k L (mk:derives G (conditions K))(mq:derives G (frm q))
 (op:derives G (nf K n (lam a t)))(nu:derives G (nf K n U))
 (ap:derives G (work K ArithmeticHereditaryProgram.Apply [two;n;lam a t;U;v]))(pos:derives G (Eq r (Succ k)))
 (h:derives G (hist (q 0)(q 5)n (root a t U) z (Succ r)L)):derives G (Eq z v).
Proof.
 pose (kids:=ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ _ _ _ n a t (normal_model _ _ mk) op).
 pose (b:=and_right _ _ _ kids). eapply (identify G K q n t U v z r k L);[exact mk|exact mq|exact b|exact nu| |exact pos|].
 - exact (ArithmeticFusedReturnedApplication.application G K one n a t U v mk ap).
 - exact (ArithmeticTypedSourceParallelContractum.history G K q n a t U z r L mk mq (and_left _ _ _ kids) b nu h).
Defined.
End ArithmeticGuardedRankTwoSweep.
Print Assumptions ArithmeticGuardedRankTwoSweep.application.
