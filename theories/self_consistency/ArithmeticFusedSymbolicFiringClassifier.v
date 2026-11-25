(** Identify the dependent classifier on a real first nested contraction:
    one endpoint is the copy of the original hidden classifier, the other
    is its codomain instantiated at the operand actually used by beta. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors
 ArithmeticLiftedPassFunctionality ArithmeticGuardedSubstitutionSweep ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicClassifierSite
 ArithmeticFusedSymbolicClassifierCopies ArithmeticFusedSymbolicClassifierCopiesAdvance ArithmeticFusedSymbolicTypedClassifier ArithmeticFusedSymbolicSelectedFire
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness
 ArithmeticOriginalApplicationOccurrences ArithmeticRetainedRouteSyntax ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticProjectedRawInput
 ArithmeticFusedZeroFrameProvider ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicFiringClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation renP:=rename_parameters.
Local Abbreviation mod W R:=(model W R (Succ W)). Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation advanced:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation input:=ArithmeticFusedSymbolicTypedClassifier.input.
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam). Local Abbreviation env:=(binary GExtend). Local Abbreviation site:=ArithmeticFusedSymbolicTypedClassifier.data.
Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass. Local Abbreviation fire:=ArithmeticFusedSymbolicSelectedFire.joined.
Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num.
Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Definition output G n B U hidden v Z:=forall J f W R old new,ext G J f->derives J (mod W R)->
 derives J (raw W R (rn f hidden)(rn f U) old)->advanced J (rn f n)(rn f B)(rn f v)old new->derives J (rename_formula f Z).
Definition carry G n B U hidden v Z J f (m:ext G J f)(go:output G n B U hidden v Z):
 output J (rn f n)(rn f B)(rn f U)(rn f hidden)(rn f v)(rename_formula f Z).
Proof.
 intros K h W R old new mh mr val advance;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in val;repeat rewrite rename_term_comp in advance.
 exact (go K _ W R old new (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mh) mr val advance).
Defined.
Definition computed G P p Q I F x0 xl v vl Z (mp:derives G (conditions P))(src:derives G (input P p))
 (T:derives G (tables Q))(M:derives G (mod (Q 3)(Q 2)))(H:derives G (seen Q (p 6)x0 xl v vl))
 (mf:derives G (mod I F))(physical:derives G (raw I F (p 9)(p 10)x0))
 (su:sc G (p 6)(p 10))(sb:sc G (Succ(p 6))(p 7))(sa:sc G (Succ(p 6))(p 9))
 (go:output G (p 6)(p 7)(p 10)(p 11)v Z):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicTypedClassifier.construct G P p Z mp src);intros J f R x old m mr copy.
 pose proof (m _ T) as tp;unfold tables in tp;cbn [rename_formula] in tp;rewrite ArithmeticLiftedPassProgram.model_ren in tp.
 pose proof (m _ M) as mm;rewrite model_rename in mm. pose proof (m _ H) as ss;rewrite ArithmeticLiftedPassFunctionality.seen_ren in ss.
 pose proof (m _ mf) as mw;rewrite model_rename in mw. pose proof (m _ physical) as sr;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in sr.
 eapply (ArithmeticFusedSymbolicClassifierCopiesAdvance.from_copies J (rs f p)(rs f Q) _ R x old (rn f I)(rn f F)(rn f x0)(rn f xl)(rn f v)(rn f vl) _
 tp mm ss mr copy mw sr (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)).
 intros K h new mh adv;pose proof (mh _ mr) as rm;rewrite model_rename in rm.
 pose (original:=and_left _ _ _ (and_right _ _ _ copy));pose proof (mh _ original) as result;rewrite fact_rename in result.
 exact (carry _ _ _ _ _ _ _ _ _ m go K h _ (rn h R)(rn h old) new mh rm result adv).
Defined.
Definition at_origin G X K Q n E A B c x U V s body x0 xl v vl Z (mp:derives G (conditions(obs X)))(mk:derives G (models K))
 (idx:derives G (num K c Zero))(src:derives G (origin X (Succ n)(env E (pi A B))(var c)x (pi U V) s))
 (hu:derives G (typed (obs X) n E (lam A body)(pi A B)))
 (T:derives G (tables Q))(M:derives G (mod (Q 3)(Q 2)))(H:derives G (seen Q n x0 xl v vl))
 (physical:derives G (raw (K 0)(K 1) x (lam A body)x0))
 (go:output G n B (lam A body)(s 6)v Z):derives G Z.
Proof.
 pose (p:=site E A B body n c x s).
 pose (row:=ArithmeticFusedSymbolicClassifierSite.input G X K n E A B c x U V s body mp mk idx src hu).
 pose (arg:=and_left _ _ _ (and_right _ _ _ row)).
 eapply (ArithmeticFusedSymbolicClassifierSite.scopes G (obs X) n E (lam A body) A B x (p 17)(p 18) Z mp hu arg);intros J f m su sb sa.
 pose proof (m _ row) as sr;rewrite ArithmeticFusedSymbolicTypedClassifier.input_ren in sr. pose proof (m _ mp) as pm;rewrite conditions_rename in pm.
 pose proof (m _ T) as tp;unfold tables in tp;cbn [rename_formula] in tp;rewrite ArithmeticLiftedPassProgram.model_ren in tp.
 pose proof (m _ M) as mm;rewrite model_rename in mm. pose proof (m _ H) as ss;rewrite ArithmeticLiftedPassFunctionality.seen_ren in ss.
 pose proof (m _ (and_left _ _ _ mk)) as mw;rewrite model_rename in mw. pose proof (m _ physical) as raw0;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in raw0.
 exact (computed J (renP f (obs X))(rs f p)(rs f Q)(rn f (K 0))(rn f (K 1))(rn f x0)(rn f xl)(rn f v)(rn f vl) _ pm sr tp mm ss mw raw0 su sb sa
 (carry _ _ _ _ _ _ _ _ _ m go)).
Defined.
Theorem at_firing G X K p n E A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab Z
 (mp:derives G (conditions(obs X)))(mk:derives G (models K))(idx:derives G (num K c Zero))
 (src:derives G (origin X (Succ n)(env E (pi A B))(var c)x (pi U V) s))(hu:derives G (typed (obs X) n E (lam A body)(pi A B)))
 (T:derives G (tables(pass p)))(M:derives G (mod ((pass p)3)((pass p)2)))
 (hit:derives G (fire p K Zero (lam A body) weight x xl outer t tag z n body r k m u a x0 b0 y b v lab))
 (go:output G n B (lam A body)(s 6)v Z):derives G Z.
Proof.
 pose (image:=and_left _ _ _ hit);pose (event:=and_right _ _ _ hit).
 eapply (at_origin G X K (pass p) n E A B c x U V s body x0 b0 v lab Z mp mk idx src hu T M);
 [eapply and_left;eapply and_left;exact event|eapply and_left;do 2 eapply and_right;exact image|exact go].
Qed.
End ArithmeticFusedSymbolicFiringClassifier.
Print Assumptions ArithmeticFusedSymbolicFiringClassifier.at_firing.
