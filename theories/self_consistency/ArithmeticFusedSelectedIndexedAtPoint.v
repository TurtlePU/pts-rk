(** Complete the initial high-gate history for every actual operand
    shape. All source marks, prices, tables and the greedy clock are
    chosen from the captured typing and its real substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationAllocation
 ArithmeticFusedPathDeclarationLambdaSeed ArithmeticFusedPathDeclarationSelectedProduct ArithmeticDevelopedClassifierNormal ArithmeticDevelopedCapturedLive ArithmeticDiscreteOrder ArithmeticNormalizedProgram
 ArithmeticFusedSelectedIndexedCases ArithmeticFusedSelectedIndexedHighPrice ArithmeticFusedSelectedIndexedEndpoint ArithmeticProjectedRawInput ArithmeticParallelPassObservation
 ArithmeticTypingOffsetParameters ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedAtPoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation bounds:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation endpoint:=ArithmeticFusedSelectedIndexedEndpoint.use. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation srt:=(unary TSort).
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation op:=ArithmeticTypingOffsetParameters.rename_parameters.
Theorem history G Q F T A v r p q root s D C V t U c d w control y S P R W B result (X:=Settings(dst F T A)P R W B)
 (base:basis G Q F T A(wide v)v r p q root s D C)(depth:derives G(Eq(r 0)(root 0)))(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V))
 (M:derives G(ready X))(decl:derives G(ArithmeticSelectedDeclarationHead.inputs S(prefixes X)(obs X)))(paid:derives G(bounds Q w))
 (classified:derives G(ty Q(Succ(s 0))(s 1)t U))(formation:derives G(ty(obs X)(Succ(s 0))(s 1)U(srt c)))
 (credit:derives G(Le(r 8)d))(clock:derives G(frame control))(scope:sc G(s 0)(s 3))(raw:val G w(s 0)(s 2)(s 3)U y)
 (go:endpoint G X control(s 0)y d result):derives G result.
Proof.
 pose(data:=ArithmeticFusedPathDeclarationHead.ready base).
 pose(normal:=ArithmeticDevelopedClassifierNormal.fixed G Q(dst F T A)v(Succ(s 0))(s 1)t U(and_left _ _ _ data)(and_left _ _ _ (and_right _ _ _ data))(ArithmeticFusedPathDeclarationHead.small base)(ArithmeticFusedPathDeclarationHead.funds base)classified).
 pose(limit:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)[Succ(s 0);s 1;t;U]3 classified))(and_right _ _ _ paid)).
 pose(seed:=ArithmeticDevelopedCapturedLive.seed_at G Q F T A(wide v)v r p q root s D C V U c d w control S P R W B base depth M decl point normal formation paid limit credit clock).
 pose(actual:=ArithmeticFusedPathDeclarationLambdaSeed.actual_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base point).
 eapply ArithmeticFusedSelectedIndexedCases.at_seed;[exact seed|exact actual|exact scope|exact raw| | |exact go].
 - intros J f L B0 m eq.
   pose(held:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in held.
   pose proof(m _ point)as hit;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in hit.
   exact(ArithmeticFusedPathDeclarationSelectedProduct.physical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held hit eq).
 - intros J f m no.
   pose(held:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in held.
   pose proof(m _ point)as hit;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in hit.
   exact(ArithmeticFusedSelectedIndexedHighPrice.neutral J(rename_parameters f Q)(op f F)(rn f T)(rn f A)(rn f v)(rr f r)(rr f p)(rr f q)(rr f root)(rr f s)(rn f D)(rn f C)(rn f V)
    (rn f U)(rn f c)(op f P)(rn f R)(rn f W)(rn f B)held hit no).
Qed.
End ArithmeticFusedSelectedIndexedAtPoint.
Print Assumptions ArithmeticFusedSelectedIndexedAtPoint.history.
