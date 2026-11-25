(** An original application along a neutral spine inherits the codomain grade of its operator, including when the product sort is witnessed only in a larger model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticParallelPassBounds ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticCapturedLowerEntry ArithmeticCapturedGeneratedHeads ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticCapturedPairedBinders ArithmeticCapturedBinderSources ArithmeticCapturedLambdaTyping ArithmeticCapturedProductTyping ArithmeticCapturedBetaEndpoint ArithmeticTypedSourceTransfer.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticNormalizedFacts ArithmeticCapturedSelectedHead ArithmeticCapturedApplicationSubstitution ArithmeticCapturedApplicationRead ArithmeticCapturedWeakApplication ArithmeticNormalizedApplicationOrigin ArithmeticSelectedVariableClassifier ArithmeticSourceBetaApplicationParts ArithmeticJointBetaInputs.
From PTSrk.SelfConsistency Require Import ArithmeticTypedRankDescent ArithmeticTypedProductGrades ArithmeticTypedEnvironment ArithmeticFusedZeroHead ArithmeticTypedSourceTransfer ArithmeticFusedReturnedDescent.
Module ArithmeticNeutralSpineGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation cls:=ArithmeticTypedEnvironmentSyntax.classified.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Abbreviation orig:=ArithmeticNormalizedApplicationOrigin.parts.
Definition priced Q r n D T:=And (nf Q n T)(cls Q r n D T).
Lemma priced_ren Q r n D T f:rename_formula f (priced Q r n D T)=priced (rename_parameters f Q)(rn f r)(rn f n)(rn f D)(rn f T).
Proof. unfold priced;cbn [rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticTypedEnvironmentSyntax.classified_rename;reflexivity. Qed.
Lemma priced_sub Q r n D T f:subst_formula f (priced Q r n D T)=priced (subst_parameters f Q)(subst_term f r)(subst_term f n)(subst_term f D)(subst_term f T).
Proof. unfold priced;cbn [subst_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticTypedEnvironmentSyntax.classified_subst;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Theorem application G P Q r n D F a T A B ca av cb bv t h j (M:derives G (conditions Q))(I:derives G (inc P Q))
 (O:derives G (orig P n D F a T A B ca av cb bv t h j))(C:derives G (priced Q r n D (pi A B))):
 derives G (And (ArithmeticTypedProductGrades.bounds av bv r)(priced Q r n D T)).
Proof.
 pose proof (ArithmeticFusedZeroHead.first G Q ArithmeticBinaryConstructors.PiNode n A B M (and_left _ _ _ C)) as na.
 assert (da:derives G (ty Q n D A(srt ca))) by (eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ I);get O).
 assert (db:derives G (ty Q (Succ n)(xt D A) B(srt cb))) by (eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ I);get O).
 assert (va:derives G (raw Q Natural [ca;av])) by (eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I);get O).
 assert (vb:derives G (raw Q Natural [cb;bv])) by (eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I);get O).
 pose proof (ArithmeticTypedRankDescent.classified_bounds G Q r n D A B ca av cb bv M na da db va vb (and_right _ _ _ C)) as grades.
 apply and_intro;[exact grades|apply and_intro;[eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ I);get O|]].
 eapply (ArithmeticTypedEnvironment.class_intro G Q r n D T cb bv);[exact vb|get grades|eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ I);get O].
Qed.
End ArithmeticNeutralSpineGrade.
Print Assumptions ArithmeticNeutralSpineGrade.application.
