(** The first selected contraction uses a common, named raw classifier.
    It develops to the runtime codomain and has a counted standard path
    to the substitution into the product read by the original typing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram
 ArithmeticLiftedPassConstructors ArithmeticGuardedSubstitutionSweep ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicClassifierSite
 ArithmeticFusedSymbolicReadProduct ArithmeticFusedSymbolicFiringClassifier ArithmeticFusedSymbolicSelectedFire ArithmeticRetainedRouteSyntax
 ArithmeticProjectedRawInput ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticOriginalApplicationOccurrences
 ArithmeticSelectedStampWitness ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameProvider.
Module ArithmeticFusedSymbolicFiringProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation mod W R:=(model W R (Succ W)).
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation env:=(binary GExtend). Local Abbreviation var:=(unary TVar). Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation advanced:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation product:=ArithmeticFusedSymbolicReadProduct.product. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation fire:=ArithmeticFusedSymbolicSelectedFire.joined. Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation copies:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in field v].
Definition up G n B v old new J f (m:ext G J f)(a:advanced G n B v old new):
 advanced J (rn f n)(rn f B)(rn f v)(rn f old)(rn f new).
Proof.
 destruct a as [W R mr val C F H mf mh e so sn].
 refine (ArithmeticFusedSymbolicClassifierAdvance.Advanced _ _ _ _ _ _ (rn f W)(rn f R) _ _ (rn f C)(rn f F)(rn f H) _ _ _
  (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m so)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sn)).
 - pose proof (m _ mr) as z;rewrite model_rename in z;exact z.
 - pose proof (m _ val) as z;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in z;exact z.
 - pose proof (m _ mf) as z;rewrite model_rename in z;exact z.
 - pose proof (m _ mh) as z;rewrite ArithmeticSuperdevelopment.model_rename in z;exact z.
 - pose proof (m _ e) as z;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in z;exact z.
Defined.
Definition output G n B v L t U V d Z:=forall J f old new terminal dom cod lift,ext G J f->
 advanced J (rn f n)(rn f B)(rn f v) old new->product J (rn f n)(rn f L)(rn f t)(rn f U)(rn f V)(rn f d) old terminal dom cod lift->
 derives J (rename_formula f Z).
Definition carry G n B v L t U V d Z J f (m:ext G J f)(go:output G n B v L t U V d Z):
 output J (rn f n)(rn f B)(rn f v)(rn f L)(rn f t)(rn f U)(rn f V)(rn f d)(rename_formula f Z).
Proof.
 intros K h old new terminal dom cod lift mh a p;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in p;repeat rewrite rename_term_comp in a.
 exact (go K _ old new terminal dom cod lift (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mh) a p).
Defined.
Definition from_types G P n E A B v L x D T t U V d W R old new Z (M:derives G (conditions P))
 (hu:derives G (typed P n E L (pi A B)))(hx:derives G (typed P (Succ n)D x T))(rd:derives G (read P (Succ n)t d(pi U V)))
 (mr:derives G (mod W R))(raw0:derives G (raw W R t L old))(adv:advanced G n B v old new)(go:output G n B v L t U V d Z):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicClassifierSite.scopes G P n E L A B x D T Z M hu hx);intros J f m su _ _.
 pose proof (m _ M) as mp;rewrite conditions_rename in mp. pose proof (m _ rd) as rr;rewrite ArithmeticTypedSourcePackets.read_rename,binary_rename in rr.
 pose proof (m _ mr) as mm;rewrite model_rename in mm. pose proof (m _ raw0) as r;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in r.
 eapply (ArithmeticFusedSymbolicReadProduct.named J (rename_parameters f P)(rn f n)(rn f L)(rn f t)(rn f U)(rn f V)(rn f d)(rn f W)(rn f R)(rn f old) _ mp rr su mm r).
 intros K h terminal dom cod lift mh product0;pose (a:=up _ _ _ _ _ _ _ _ mh (up _ _ _ _ _ _ _ _ m adv)).
 exact (carry _ _ _ _ _ _ _ _ _ _ _ _ m go K h _ _ terminal dom cod lift mh a product0).
Defined.
Theorem at_firing G X K p n E A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab Z
 (mp:derives G (conditions(obs X)))(mk:derives G (copies K))(idx:derives G (num K c Zero))
 (src:derives G (origin X (Succ n)(env E (pi A B))(var c)x (pi U V) s))(hu:derives G (typed (obs X) n E (lam A body)(pi A B)))
 (T:derives G (tables(pass p)))(M:derives G (mod ((pass p)3)((pass p)2)))
 (hit:derives G (fire p K Zero (lam A body) weight x xl outer t tag z n body r k m u a x0 b0 y b v lab))
 (go:output G n B v (lam A body)(s 6)U V (s 7)Z):derives G Z.
Proof.
 pose (parts:=and_left _ _ _ (and_right _ _ _ src)).
 assert (hx:derives G (typed (obs X)(Succ n)(env E (pi A B))x(s 0))) by (field parts).
 assert (rd:derives G (read (obs X)(Succ n)(s 6)(s 7)(pi U V))) by (field parts).
 eapply (ArithmeticFusedSymbolicFiringClassifier.at_firing G X K p n E A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab Z
 mp mk idx src hu T M hit);intros J f W R old new mv mr raw0 advance.
 pose proof (mv _ mp) as mm;rewrite conditions_rename in mm;pose proof (mv _ hx) as tx;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in tx.
 pose proof (mv _ hu) as tu;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,(binary_rename TPi) in tu.
 pose proof (mv _ rd) as rr;rewrite ArithmeticTypedSourcePackets.read_rename,binary_rename in rr.
 exact (from_types J (rename_parameters f (obs X))(rn f n)(rn f E)(rn f A)(rn f B)(rn f v)(rn f(lam A body))(rn f x)(rn f(env E (pi A B)))(rn f(s 0))
 (rn f(s 6))(rn f U)(rn f V)(rn f(s 7))W R old new _ mm tu tx rr mr raw0 advance (carry _ _ _ _ _ _ _ _ _ _ _ _ mv go)).
Qed.
End ArithmeticFusedSymbolicFiringProduct.
Print Assumptions ArithmeticFusedSymbolicFiringProduct.at_firing.
