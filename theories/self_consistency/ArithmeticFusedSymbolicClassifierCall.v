(** At a copied selected-variable call, the original lambda declaration fixes
    the argument grade. Synthesize the classifier decoration under that
    declaration and charge its substitution to the physical firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticSelectedStampSupply ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticTypedSourceProductTyping ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedSymbolicClassifierRank ArithmeticFusedSymbolicClassifierStamp ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicFiringProduct
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticLambdaCallOrigin ArithmeticFreshProductGrades
 ArithmeticTypedOffsetPrefix ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces.
Module ArithmeticFusedSymbolicClassifierCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation slots:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation advance:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation ranked:=ArithmeticFusedSymbolicClassifierRank.ranked.
Local Abbreviation input:=ArithmeticLambdaCallOrigin.input. Local Abbreviation origin:=ArithmeticLambdaCallOrigin.origin.
Local Abbreviation op:=(unary TVar). Local Abbreviation pi:=(binary TPi).
Definition output G d n new Z:=forall J f,mv G J f->ranked J (rn f d)(rn f n)(rn f new)->derives J (rename_formula f Z).
Definition carry G d n new Z J f (m:mv G J f)(go:output G d n new Z):
 output J (rn f d)(rn f n)(rn f new)(rename_formula f Z).
Proof. intros K g mg row;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !rename_term_comp in row.
 exact (go K (fun j=>g(f j))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg)row). Defined.

Theorem from_components G Q D A B c a i b j p s r old d P left new Z
 (mq:derives G (conditions Q))(parts:derives G (comp Q (s 1) D A B c a i b j))
 (domain:derives G (Eq i (s 7)))(F:frame G p old s d r P)
 (R:advance G (s 1)B (r 6)left new)(go:output G d (s 1)new Z):derives G Z.
Proof.
 eapply (ArithmeticSelectedStampSupply.supply G Q);[exact mq|];intros J f S1 F0 V0 W0 H0 m Q0 M L _ _.
 pose (X:=Settings Q0 F0 V0 W0 H0).
 pose proof (m _ parts) as cc;rewrite ArithmeticTypedSourceProductTyping.components_rename in cc.
 eapply (ArithmeticFusedSymbolicClassifierStamp.at_components J X S1 _ _ _ _ _ _ _ _ _);[exact M|exact L|exact cc|].
 intros K h l flag mh decl.
 pose (S0:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ m F).
 pose (S2:=ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ mh S0).
 pose (A0:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m R).
 pose (A2:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ mh A0).
 eapply (ArithmeticFusedSymbolicClassifierRank.at_firing K (ren h X)(rn h(rn f D))(rn h(rn f A))(rn h(rn f B))(rn h(rn f i))l flag
  (slots h(slots f p))(slots h(slots f s))(slots h(slots f r))old (rn h(rn f d)) _ (rn h(rn f left))(rn h(rn f new))).
 - pose proof (mh _ M) as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;exact mm.
 - exact S2.
 - exact decl.
 - exact (mh _ (m _ domain)).
 - exact A2.
 - exact (carry _ _ _ _ _ _ _ mh (carry _ _ _ _ _ _ _ m go)).
Qed.

Definition root n (a:fs) i:=match i with 0=>n|_=>a i end.
Theorem at_selected G X a p s r old d P body U V l h tag flag cut D x A B i j left new Z
 (M:derives G (ArithmeticSelectedStampLeaves.ready X))(F:frame G p old s d r P)
 (initial:derives G (input X (root(s 1)a)body))
 (saved:derives G (origin X (root(s 1)a)body U V l h tag flag))
 (prefix:derives G (ArithmeticTypedOffsetPrefix.state (prefixes X)(Succ(s 1))(ArithmeticFreshProductGrades.ctx (root(s 1)a))cut D))
 (operator:derives G (ArithmeticTypedEnvironmentSyntax.typing (obs X)(Add (Succ(s 1))cut)D(op x)(pi A B)))
 (index:derives G (ArithmeticWorkerBodyLabelledLambda.number (obs X)x cut))
 (grades:derives G (ArithmeticRankedLookupInterfaces.grades (obs X)(Add(Succ(s 1))cut) D A B i (s 7) j (s 10)))
 (R:advance G (s 1)(a 3)(r 6)left new)(go:output G d (s 1)new Z):derives G Z.
Proof.
 pose (at_call:=ArithmeticLambdaCallOrigin.at_call G X (root(s 1)a)body U V l h tag flag cut D x A B i (s 7)j(s 10)M saved prefix operator index grades).
 pose (source:=and_left _ _ _ initial);pose (both:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ source))).
 eapply (from_components G (obs X)(a 1)(a 2)(a 3)(a 5)(a 6)(a 7)(a 8)(a 9) p s r old d P left new Z);
 [exact (and_left _ _ _ M)|exact both|exact (symmetry _ _ _ (and_left _ _ _ at_call))|exact F|exact R|exact go].
Qed.
End ArithmeticFusedSymbolicClassifierCall.
Print Assumptions ArithmeticFusedSymbolicClassifierCall.at_selected.
