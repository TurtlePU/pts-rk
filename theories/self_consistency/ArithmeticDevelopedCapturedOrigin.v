(** Initialize a hidden classifier at the very occurrence where the
    captured worker needs it. All launch data come from the two source
    premises, the actual retained path, and its original declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticAuxiliaryTypingConstructors ArithmeticCallBounds ArithmeticWorkerBodyLabelledLambda
 ArithmeticTypingOffsetParameters ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarations ArithmeticSelectedStampSupply
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationSortRanks ArithmeticDevelopedClassifierNormal ArithmeticDevelopedRetainedGrades
 ArithmeticDevelopedCapturedLive ArithmeticDevelopedSignedOrigin ArithmeticDevelopedPaidClassifier ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticParallelPassObservation ArithmeticDomainSyntax.
Module ArithmeticDevelopedCapturedOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation srt:=(unary TSort). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation frm:=ArithmeticSelectedDeclarationHead.inputs. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation offer:=ArithmeticDevelopedPaidClassifier.offer. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H)in field v].
Theorem observe G Q F T A budget v r p q root s D C t T0 c d w control Z (b:H.basis G Q F T A budget v r p q root s D C)(root_n:derives G(Eq(r 0)(root 0)))
 (size:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds Q w))(classified:derives G(ty Q(Succ(s 0))(s 1)t T0))(formation:derives G(ty(dst F T A)(Succ(s 0))(s 1)T0(srt c)))(credit:derives G(Le(r 8)d))(pass:derives G(frame control))
 (go:forall J f X S V,mv G J f->
 ArithmeticDevelopedCapturedLive.seed J X S(rn f(s 0))(rn f(s 2))(rn f(s 1))(rn f D)(rn f T0)(rn f c)(rn f(s 3))V(rn f(r 7))(rn f(r 8))(rn f d)(rn f w)(ren f control)->
 ArithmeticDevelopedSignedOrigin.offer J X(rn f w)(rn f(s 0))(rn f(s 2))(rn f(s 1))(rn f D)(rn f T0)(rn f c)(rn f(s 3))V(rn f(r 8))(rn f d)(ren f control)(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticDevelopedCapturedLive.observe G Q F T A budget v r p q root s D C t T0 c d w control Z b root_n size classified formation credit pass).
 intros J f X S V m seed0;pose(continue:=go J f X S V m seed0);destruct seed0.
 eapply(ArithmeticDevelopedSignedOrigin.at_track J X S(rn f(s 0))(rn f(s 2))(rn f(s 1))(rn f D)(rn f T0)(rn f c)(rn f(s 3))V(rn f(r 7))(rn f(r 8))(rn f d)(rn f w)(ren f control));assumption.
Qed.
End ArithmeticDevelopedCapturedOrigin.
Print Assumptions ArithmeticDevelopedCapturedOrigin.observe.
