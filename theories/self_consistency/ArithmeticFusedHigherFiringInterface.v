(** The developed hidden callee head and the caller's funded product
    interface belong to the same selected application and substitution. *)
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
Module ArithmeticFusedHigherFiringInterface.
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
Definition pin G n L X t A B d old terminal dom cod shift (eq:derives G (Eq L X))
 (p:product G n L t A B d old terminal dom cod shift):product G n X t A B d old terminal dom cod shift.
Proof.
 destruct p as [path shape shifted subA subB];destruct path as [W R mr op1 op2 M N C S F T H E models k cost std].
 assert (src:derives G (fact R (Succ W) Substitute [Zero;X;t;old])) by (eapply ArithmeticFactTransport.transport;[|exact op1];fields).
 assert (dst:derives G (fact R (Succ W) Substitute [Zero;X;pi A B;terminal])) by (eapply ArithmeticFactTransport.transport;[|exact op2];fields).
 pose (edge:=ArithmeticFusedSymbolicReadPath.Path _ _ _ _ _ _ _ _ W R mr src dst M N C S F T H E models k cost std).
 refine (ArithmeticFusedSymbolicReadProduct.Product _ _ _ _ _ _ _ _ _ _ _ _ edge shape _ _ subB).
 - eapply ArithmeticFactTransport.transport;[|exact shifted];fields.
 - eapply ArithmeticFactTransport.transport;[|exact subA];fields.
Defined.
Definition exposed_up G n old new A B d J f (m:mv G J f)(x:exposed G n old new A B d):
 exposed J (rn f n)(rn f old)(rn f new)(rn f A)(rn f B)(rn f d).
Proof.
 destruct x as [W N C S R T H E models a b i j l cost oh ha hb a' b' k out0 joint oa ob].
 destruct out0 as [V F U D Vn Tn Ch Th mr ms mn mh count dev steps].
 assert (d0:derives J (ArithmeticWorkerBodyParallelProgram.pass (rn f U)(rn f D)(rn f n)(pi (rn f a)(rn f b))(pi (rn f a')(rn f b'))))
  by (pose proof (m _ dev) as h;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,!binary_rename in h;exact h).
 assert (s0:derives J (ArithmeticHeadPathProgram.fact (rn f Ch)(rn f Th)(rn f n)(rn f new)(rn f k)(pi (rn f a')(rn f b'))))
  by (pose proof (m _ steps) as h;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in h;exact h).
 pose (out1:=ArithmeticGuardedHeadStorePath.Path _ _ _ _ _ _ _ (rn f V)(rn f F)(rn f U)(rn f D)(rn f Vn)(rn f Tn)(rn f Ch)(rn f Th)
   ltac:(lift m mr model_rename) ltac:(lift m ms ArithmeticSuperdevelopment.model_rename) ltac:(lift m mn ArithmeticNormalizedFacts.model_rename)
   ltac:(lift m mh ArithmeticHeadPathProgram.model_rename) (m _ count)d0 s0).
 refine (ArithmeticFusedSymbolicResidualProduct.Exposed _ _ _ _ _ _ _ (rn f W)(rn f N)(rn f C)(rn f S)(rn f R)(rn f T)(rn f H)(rn f E)
   _ (rn f a)(rn f b)(rn f i)(rn f j)(rn f l)(m _ cost) _ _ _ (rn f a')(rn f b')(rn f k)out1(m _ joint) _ _).
 - lift m models ArithmeticStandardChainSyntax.chain_rename.
 - pose proof (m _ oh) as h;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in h;exact h.
 - lift m ha ArithmeticStandardProgram.fact_rename.
 - lift m hb ArithmeticStandardProgram.fact_rename.
 - lift m oa ArithmeticSuperdevelopmentBinder.observed_rename.
 - lift m ob ArithmeticSuperdevelopmentBinder.observed_rename.
Defined.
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
 (go:forall J g old new terminal dom cod sh root script,mv G J g->
    ArithmeticFusedSymbolicClassifierAdvance.advanced J (rn g(p 2))(rn g B)(rn g v)old new->
    product J (rn g(p 2))(rn g(lam A body))(rn g(s 6))(rn g U)(rn g V)(rn g(s 7))old terminal dom cod sh->
    exposed J (rn g(p 2))old new dom cod (rn g(s 7))->
    interface J root (rn g(p 2))(rn g(p 3))dom cod (pi (rn g aa)(rn g bb))(rn g(p 12))script (rn g aa)(rn g bb)(rn g av)(rn g bv)->
    derives J (rename_formula g Z)):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicDevelopedHead.at_firing G X K liftp (p 2)(p 3)A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab Z mp mk idx src hu T M hit).
 intros J g old new terminal dom cod sh m0 adv rawprod exp0.
 pose (pinned:=pin _ _ _ (rn g(wx 7)) _ _ _ _ _ _ _ _ _ (symmetry _ _ _ (m0 _ pin0))rawprod).
 pose proof (m0 _ parent) as par;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,at_model_rename in par.
 pose proof (m0 _ inc) as incl;rewrite ArithmeticTypedSourceTransfer.includes_rename,at_model_rename in incl.
 pose (rd:=ArithmeticFusedHigherComponentScripts.components J (at_model(moved g w))(rename_parameters g Q)(ren g qp)(rn g(p 2))(rn g(p 3))
   (rn g(wx 7))(rn g(s 6))(rn g U)(rn g V)(rn g(s 7))old terminal dom cod sh (rn g W)(rn g R)(rn g prod)(rn g(p 12))(rn g countlift)
   (rn g ar)(rn g br)(rn g aa)(rn g bb)(rn g L)(rn g H)(rn g(Succ(p 2)))(rn g(xt(p 3)(wa 7)))(rn g(app(var c)x))(rn g arg)(rn g(wc 7))
   (rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g h)(rn g j)(rn g d)(rn g F)(rn g Vn)(rn g oz)pinned
   ltac:(lift m0 mat model_rename) ltac:(lift m0 physical ArithmeticProductResidualHistories.branches_ren)
   ltac:(lift m0 mq conditions_rename) ltac:(lift m0 fr ArithmeticParallelPassObservation.frame_rename) incl par ltac:(lift m0 kids ArithmeticCapturedDependentApplication.smaller_ren)).
 pose (O0:=ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m0 O).
 pose proof (and_left _ _ _ par) as operator;rewrite (binary_rename GExtend) in operator.
 eapply (ArithmeticFusedHigherProductInterface.literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   _ (rename_parameters g Q)(ren g qp)(rn g(app(var c)x))(rn g U)(rn g V)(rn g(s 6))(rn g(s 7))old terminal dom cod sh (rn g aa)(rn g bb)
   (rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g L)(rn g H) _ O0 operator pinned rd).
 intros D f root script m1 full;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m1 adv) as adv1;repeat rewrite rename_term_comp in adv1.
 pose proof (ArithmeticFusedSymbolicClassifierHead.product_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ m1 rawprod) as prod1;repeat rewrite rename_term_comp in prod1.
 pose proof (exposed_up _ _ _ _ _ _ _ _ _ m1 exp0) as ex1;repeat rewrite rename_term_comp in ex1.
 unfold ArithmeticSourcePremiseInduction.acted in full;repeat rewrite rename_term_comp in full.
 exact (go D (fun i=>f(g i)) _ _ _ _ _ _ root script (ArithmeticSourceStageSelection.compose _ _ _ _ _ m0 m1)adv1 prod1 ex1 full).
Qed.
End ArithmeticFusedHigherFiringInterface.
Print Assumptions ArithmeticFusedHigherFiringInterface.exposed_up.
Print Assumptions ArithmeticFusedHigherFiringInterface.at_firing.
