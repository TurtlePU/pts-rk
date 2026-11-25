(** Identify the two raw components of the symbolically exposed product
    with the source projection.  The original strict children and the two
    actual component scripts then read their original numeric grades. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticRankedSubstitutionOffset ArithmeticSubstitutionCrossModel ArithmeticProductResidualHistories ArithmeticGreedyProductGrades ArithmeticFusedSymbolicPlateauSweep
 ArithmeticFusedSymbolicReadPath ArithmeticFusedSymbolicReadProduct ArithmeticNormalizedApplicationOrigin ArithmeticNeutralLiteralEndpoint ArithmeticTypedSourceTransfer
 ArithmeticFusedCompactVariableOrigin ArithmeticCapturedDependentApplication ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticFusedSymbolicFiringProduct
 ArithmeticSelectedStampWitness ArithmeticOccurrenceVariableAction ArithmeticOccurrenceCopyDescent ArithmeticOriginalApplicationOccurrences ArithmeticTypedEnvironmentSyntax
 ArithmeticRetainedRouteSyntax ArithmeticLiftedPassConstructors ArithmeticFusedSymbolicSelectedFire ArithmeticFusedSymbolicClassifierAdvance.
Module ArithmeticFusedHigherComponentScripts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation product:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation branches:=ArithmeticProductResidualHistories.branches.
Local Abbreviation reading:=ArithmeticGreedyProductGrades.reading.
Local Abbreviation smaller:=ArithmeticNeutralLiteralEndpoint.smaller.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation includes:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation mod W R:=(model W R (Succ W)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Local Ltac fields:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Record readings G Q q n D dom cod aa bb ca av cb bv r L H:=Readings {
 domain:reading G Q q n D dom aa ca av r L;
 codomain:reading G Q q (Succ n)(xt D aa) cod bb cb bv r H }.
Theorem components G P Q q n D U t A B d old terminal dom cod lift W R prod r xl ar br aa bb L H
 srcn srcD f x cls ca av cb bv h j b F V z
 (p0:product G n U t A B d old terminal dom cod lift)(mr:derives G (mod W R))
 (phys:derives G (branches W R q n Zero U A B prod r xl ar br aa bb L H))
 (mq:derives G (conditions Q))(mp:derives G (frame q))(inc:derives G (includes P Q))
 (origin:derives G (parts P srcn srcD f x cls A B ca av cb bv h j b))
 (child:derives G (smaller Q n D F V aa bb z ca cb)):
 readings G Q q n D dom cod aa bb ca av cb bv r L H.
Proof.
 destruct p0 as [path shape shift first second].
 pose (W0:=ArithmeticFusedSymbolicReadPath.source_bound _ _ _ _ _ _ _ _ path).
 pose (R0:=ArithmeticFusedSymbolicReadPath.source_table _ _ _ _ _ _ _ _ path).
 pose (model0:=ArithmeticFusedSymbolicReadPath.source_model _ _ _ _ _ _ _ _ path).
 pose (lifts:=ArithmeticRankedSubstitutionOffset.agree G W R W0 R0 Zero U xl lift mr model0 (and_left _ _ _ phys) shift).
 pose (a:=ArithmeticSubstitutionCrossModel.unique G W R W0 R0 Zero U A ar dom mr model0 (and_left _ _ _ (and_right _ _ _ phys)) first).
 assert (src:derives G (fact R (Succ W) Substitute [Succ Zero;lift;B;br])).
 { eapply (ArithmeticFactTransport.transport _ _ _ _ [Succ Zero;xl;B;br]);[fields|field phys]. }
 pose (v:=ArithmeticSubstitutionCrossModel.unique G W R W0 R0 (Succ Zero) lift B br cod mr model0 src second).
 pose (da:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ child))).
 pose (db:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))).
 pose (pr:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ phys))).
 constructor;constructor;try assumption.
 - exact (and_right _ _ _ da).
 - apply and_intro;[exact (and_left _ _ _ da)|eapply (ArithmeticTypedSourceTransfer.numeric G P Q Natural [ca;av] inc);field origin].
 - eapply (ArithmeticFusedSymbolicPlateauSweep.rename_history G q n ar dom aa aa r L a);[apply eq_reflexivity|field pr].
 - exact (and_right _ _ _ db).
 - apply and_intro;[exact (and_left _ _ _ db)|eapply (ArithmeticTypedSourceTransfer.numeric G P Q Natural [cb;bv] inc);field origin].
 - eapply (ArithmeticFusedSymbolicPlateauSweep.rename_history G q (Succ n) br cod bb bb r H v);[apply eq_reflexivity|field pr].
Qed.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation advanced:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation fire:=ArithmeticFusedSymbolicSelectedFire.joined.
Local Ltac moved mv H law:=let a:=fresh in pose proof (mv _ H) as a;rewrite law in a;exact a.
(** The inner application supplies the two symbolic edges. Its enclosing
    application supplies the actual projected scripts and the strict sorts. *)
Theorem at_firing G X K p n E A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab
 Q q W R prod count lift ar br aa bb L H arg cls ca av cb bv h j d F Vn C Z
 (mp:derives G (conditions(obs X)))(mk:derives G (ArithmeticOccurrenceCopyDescent.models K))
 (idx:derives G (ArithmeticOccurrenceVariableAction.num K c Zero))
 (src:derives G (ArithmeticOriginalApplicationOccurrences.origin X (Succ n)(xt E (pi A B))(var c)x (pi U V) s))
 (hu:derives G (ArithmeticTypedEnvironmentSyntax.typing (obs X)n E (lam A body)(pi A B)))
 (T:derives G (ArithmeticLiftedPassConstructors.tables(pass p)))(M:derives G (mod ((pass p)3)((pass p)2)))
 (hit:derives G (fire p K Zero (lam A body) weight x xl outer t tag z n body r k m u a x0 b0 y b v lab))
 (mr:derives G (mod W R))(physical:derives G (branches W R q n Zero (lam A body) U V prod count lift ar br aa bb L H))
 (mq:derives G (conditions Q))(fr:derives G (frame q))(inc:derives G (includes (obs X) Q))
 (parent:derives G (parts (obs X)(Succ n)(xt E (pi A B))(app(var c)x)arg cls U V ca av cb bv h j d))
 (child:derives G (smaller Q n E F Vn aa bb C ca cb))
 (go:forall J f old new terminal dom cod l,ext G J f->advanced J (rn f n)(rn f B)(rn f v) old new->
    product J (rn f n)(rn f(lam A body))(rn f(s 6))(rn f U)(rn f V)(rn f(s 7))old terminal dom cod l->
    readings J (rename_parameters f Q)(ren f q)(rn f n)(rn f E)dom cod (rn f aa)(rn f bb)(rn f ca)(rn f av)
     (rn f cb)(rn f bv)(rn f count)(rn f L)(rn f H)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicFiringProduct.at_firing G X K p n E A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab Z mp mk idx src hu T M hit).
 intros J f old new terminal dom cod l mv advance product0.
 eapply (go J f old new terminal dom cod l mv advance product0).
 eapply (components J (rename_parameters f (obs X))(rename_parameters f Q)(ren f q)(rn f n)(rn f E)
   (rn f(lam A body))(rn f(s 6))(rn f U)(rn f V)(rn f(s 7))old terminal dom cod l
   (rn f W)(rn f R)(rn f prod)(rn f count)(rn f lift)(rn f ar)(rn f br)(rn f aa)(rn f bb)(rn f L)(rn f H)
   (rn f(Succ n))(rn f(xt E(pi A B)))(rn f(app(var c)x))(rn f arg)(rn f cls)
   (rn f ca)(rn f av)(rn f cb)(rn f bv)(rn f h)(rn f j)(rn f d)(rn f F)(rn f Vn)(rn f C) product0).
 - moved mv mr model_rename.
 - moved mv physical ArithmeticProductResidualHistories.branches_ren.
 - moved mv mq conditions_rename.
 - moved mv fr ArithmeticParallelPassObservation.frame_rename.
 - moved mv inc ArithmeticTypedSourceTransfer.includes_rename.
 - moved mv parent ArithmeticNormalizedApplicationOrigin.parts_ren.
 - moved mv child ArithmeticCapturedDependentApplication.smaller_ren.
Qed.
End ArithmeticFusedHigherComponentScripts.
Print Assumptions ArithmeticFusedHigherComponentScripts.components.
Print Assumptions ArithmeticFusedHigherComponentScripts.at_firing.
