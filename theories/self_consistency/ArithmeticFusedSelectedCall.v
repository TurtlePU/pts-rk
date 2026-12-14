(** Recover the lexical classifier occurrence from the original lambda
    declaration and selected variable lookup, including a generated
    operand which has further redexes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticSelectedStampSupply ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticTypedSourceProductTyping ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta
 ArithmeticFusedSymbolicClassifierRank ArithmeticFusedSymbolicClassifierStamp ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicFiringProduct
 ArithmeticFusedSelectedObserver ArithmeticFusedSelectedClassifier ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceStageSelection
 ArithmeticSourceModelWitnesses ArithmeticLambdaCallOrigin ArithmeticFreshProductGrades ArithmeticTypedOffsetPrefix ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces ArithmeticCapturedBetaEndpoint.
Module ArithmeticFusedSelectedCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation slots:=ArithmeticFusedSymbolicClassifierRank.slots.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation advance:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation marked:=ArithmeticFusedSymbolicClassifierStamp.marked.
Local Abbreviation packet:=ArithmeticFusedSelectedObserver.output. Local Abbreviation owners:=ArithmeticFusedSelectedClassifier.owners.
Local Abbreviation input:=ArithmeticLambdaCallOrigin.input. Local Abbreviation origin:=ArithmeticLambdaCallOrigin.origin.
Local Abbreviation op:=(unary TVar). Local Abbreviation pi:=(binary TPi).
Definition receive G Q D A B i (p s r:fs) d new extra Z:=
 forall J f Y l h,mv G J f->obs Y=rename_parameters f Q->derives J (ArithmeticSelectedStampLeaves.ready Y)->
 derives J (marked Y (rn f(s 1))(rn f D)(rn f A)(rn f B)(rn f i)l h)->
 forall W R C T,packet J (slots Y (act f p)(act f s)(act f r)(rn f d)(rn f B)l h(rn f new)W R C T)
 (owners Y (act f p))(rn f extra)(rename_formula f Z).
Theorem from_components G Q D A B c a i b j p s r old d P left new extra Z
 (mq:derives G (conditions Q))(parts:derives G (comp Q (s 1) D A B c a i b j))
 (domain:derives G (Eq i (s 7)))(F:frame G p old s d r P)
 (R:advance G (s 1)B (r 6)left new)(go:receive G Q D A B i p s r d new extra Z):derives G Z.
Proof.
 eapply (ArithmeticSelectedStampSupply.supply G Q);[exact mq|];intros J f S1 F0 V0 W0 H0 m Q0 M L _ _.
 pose (X:=Settings Q0 F0 V0 W0 H0).
 pose proof (m _ parts) as cc;rewrite ArithmeticTypedSourceProductTyping.components_rename in cc.
 eapply (ArithmeticFusedSymbolicClassifierStamp.at_components J X S1 _ _ _ _ _ _ _ _ _);[exact M|exact L|exact cc|].
 intros K h l flag mh marked0;pose (fh:=fun j=>h(f j));pose (together:=ArithmeticSourceStageSelection.compose G J K f h m mh).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose (Y:=ren h X).
 pose proof (mh _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm.
 rewrite !rename_term_comp in marked0.
 eapply (ArithmeticFusedSelectedClassifier.at_firing K Y (rn fh D)(rn fh A)(rn fh B)(rn fh i)l flag
  (act fh p)(act fh s)(act fh r)old (rn fh d) _ (rn fh left)(rn fh new)(rn fh extra)).
 - exact mm.
 - exact (ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ together F).
 - exact marked0.
 - exact (together _ domain).
 - exact (ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ together R).
 - apply (go K fh Y l flag together);[|exact mm|exact marked0].
   change (rename_parameters h (rename_parameters f Q)=rename_parameters fh Q);exact (ArithmeticCapturedBetaEndpoint.model_comp Q f h).
Qed.
Definition root n (a:fs) i:=match i with 0=>n|_=>a i end.
Theorem at_selected G X a p s r old d P body U V l h tag flag cut D x A B i j left new extra Z
 (M:derives G (ArithmeticSelectedStampLeaves.ready X))(F:frame G p old s d r P)
 (initial:derives G (input X (root(s 1)a)body))
 (saved:derives G (origin X (root(s 1)a)body U V l h tag flag))
 (prefix:derives G (ArithmeticTypedOffsetPrefix.state (prefixes X)(Succ(s 1))(ArithmeticFreshProductGrades.ctx (root(s 1)a))cut D))
 (operator:derives G (ArithmeticTypedEnvironmentSyntax.typing (obs X)(Add (Succ(s 1))cut)D(op x)(pi A B)))
 (index:derives G (ArithmeticWorkerBodyLabelledLambda.number (obs X)x cut))
 (grades:derives G (ArithmeticRankedLookupInterfaces.grades (obs X)(Add(Succ(s 1))cut) D A B i (s 7) j (s 10)))
 (R:advance G (s 1)(a 3)(r 6)left new)
 (go:receive G (obs X)(a 1)(a 2)(a 3)(a 7)p s r d new extra Z):derives G Z.
Proof.
 pose (at_call:=ArithmeticLambdaCallOrigin.at_call G X (root(s 1)a)body U V l h tag flag cut D x A B i (s 7)j(s 10)M saved prefix operator index grades).
 pose (source:=and_left _ _ _ initial);pose (both:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ source))).
 eapply (from_components G (obs X)(a 1)(a 2)(a 3)(a 5)(a 6)(a 7)(a 8)(a 9) p s r old d P left new extra Z);
 [exact (and_left _ _ _ M)|exact both|exact (symmetry _ _ _ (and_left _ _ _ at_call))|exact F|exact R|exact go].
Qed.
End ArithmeticFusedSelectedCall.
Print Assumptions ArithmeticFusedSelectedCall.at_selected.
