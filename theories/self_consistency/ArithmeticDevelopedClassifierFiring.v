(** At the original selected firing, construct both actual classifier readings
    of the caller's normal product and retain the price of the developed script. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticFactTransport ArithmeticFusedSymbolicReadProduct
 ArithmeticFusedSymbolicReadPath ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicDevelopedHead ArithmeticFusedSymbolicFiringProduct
 ArithmeticFusedSymbolicClassifierHead ArithmeticFusedSymbolicClassifierAdvance ArithmeticGuardedHeadStorePath ArithmeticStandardChainSyntax ArithmeticStandardProgram
 ArithmeticSuperdevelopment ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentBinder
 ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticFusedHigherComponentScripts ArithmeticFusedHigherProductInterface ArithmeticSourceBetaLeafCases
 ArithmeticNormalizedApplicationOrigin ArithmeticNeutralLiteralEndpoint ArithmeticCapturedDependentApplication ArithmeticTypedSourceTransfer ArithmeticParallelPassObservation
 ArithmeticProductResidualHistories ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction
 ArithmeticOriginalApplicationOccurrences ArithmeticLiftedPassConstructors ArithmeticRetainedRouteSyntax ArithmeticFusedSymbolicSelectedFire ArithmeticGreedyBetaInterfaces
 ArithmeticSourceStageSelection ArithmeticSourcePremiseInduction ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedClassifierCaller ArithmeticFusedHigherFiringInterface ArithmeticTypedSourcePackets.
Module ArithmeticDevelopedClassifierFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation product:=ArithmeticFusedSymbolicReadProduct.product. Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation mod W R:=(model W R (Succ W)).
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation includes:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation origins:=ArithmeticSelectedStampWitness.obs. Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation fire:=ArithmeticFusedSymbolicSelectedFire.joined. Local Abbreviation smaller:=ArithmeticNeutralLiteralEndpoint.smaller.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts. Local Abbreviation branches:=ArithmeticProductResidualHistories.branches.
Local Abbreviation interface:=ArithmeticGreedyBetaInterfaces.interface.
Local Ltac fields:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let k:=constr:(and_right _ _ _ H) in field k].
Local Ltac lift m h law:=let a:=fresh in pose proof (m _ h) as a;rewrite law in a;exact a.
Theorem at_firing G e ma mb mc mr md ind height w p wa wc wt wx limit oq oi oh ou oz
 X K liftp A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab
 Q qp W R prod countlift ar br aa bb L H arg ca av cb bv h j d F Vn Z
 (O:obs G e ma mb mc mr md ind height w p wa wc wt wx limit oq oi oh ou oz)
 (mp:derives G (conditions(origins X)))(mk:derives G (ArithmeticOccurrenceCopyDescent.models K))(idx:derives G (ArithmeticOccurrenceVariableAction.num K c Zero))
 (src:derives G (ArithmeticOriginalApplicationOccurrences.origin X (Succ(p 2))(xt(p 3)(pi A B))(var c)x(pi U V)s))
 (hu:derives G (ty (origins X)(p 2)(p 3)(lam A body)(pi A B)))
 (T:derives G (ArithmeticLiftedPassConstructors.tables(pass liftp)))(M:derives G (mod ((pass liftp)3)((pass liftp)2)))
 (hit:derives G (fire liftp K Zero (lam A body) weight x xl outer t tag z (p 2) body r k m u a x0 b0 y b v lab))
 (pin0:derives G (Eq (wx 7)(lam A body)))(mat:derives G (mod W R))
 (physical:derives G (branches W R qp (p 2) Zero (wx 7) U V prod (p 12) countlift ar br aa bb L H))
 (mq:derives G (conditions Q))(fr:derives G (ArithmeticParallelPassObservation.frame qp))(inc:derives G (includes (at_model w) Q))
 (parent:derives G (parts (at_model w)(Succ(p 2))(xt(p 3)(wa 7))(app(var c)x)arg(wc 7)U V ca av cb bv h j d))
 (kids:derives G (smaller Q (p 2)(p 3)F Vn aa bb oz ca cb))
 (go:forall J g old new P before after,mv G J g->derives J(conditions P)->derives J(Le after before)->
    derives J(ArithmeticTypedSourcePackets.read P (rn g(p 2))old before(pi(rn g aa)(rn g bb)))->
    derives J(ArithmeticTypedSourcePackets.read P (rn g(p 2))new after(pi(rn g aa)(rn g bb)))->
    ArithmeticFusedSymbolicClassifierAdvance.advanced J (rn g(p 2))(rn g B)(rn g v)old new->
    derives J(rename_formula g Z)):derives G Z.
Proof.
 eapply (ArithmeticFusedHigherFiringInterface.at_firing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 X K liftp A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab Q qp W R prod countlift ar br aa bb L H arg ca av cb bv h j d F Vn Z
 O mp mk idx src hu T M hit pin0 mat physical mq fr inc parent kids).
 intros J g old new terminal dom cod sh root script m1 ad path site caller.
 eapply (ArithmeticDevelopedClassifierCaller.at_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ad path caller).
 intros D f P bef aft m2 models fee rd0 rd1;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(ad1:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m2 ad);repeat rewrite rename_term_comp in ad1.
 rewrite ArithmeticBinaryConstructors.binary_rename in rd0,rd1;repeat rewrite rename_term_comp in rd0,rd1.
 exact(go D (fun i=>f(g i)) _ _ P bef aft (ArithmeticSourceStageSelection.compose _ _ _ _ _ m1 m2)models fee rd0 rd1 ad1).
Qed.
End ArithmeticDevelopedClassifierFiring.
Print Assumptions ArithmeticDevelopedClassifierFiring.at_firing.
