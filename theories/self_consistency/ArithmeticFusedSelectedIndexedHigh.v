(** Full paid launch at a captured high gate whose original operand is
    a lambda. Recover its physical lambda and the retained type receipt
    from the offset; neither the copied mark nor product prices are inputs. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationAllocation ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedPathDeclarationLambdaSeed ArithmeticFusedPathDeclarationHighStart ArithmeticDevelopedClassifierNormal ArithmeticFusedSelectedIndexedSigned ArithmeticFusedSelectedIndexedEndpoint
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticProjectedRawInput ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedHigh.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation bounds:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation endpoint:=ArithmeticFusedSelectedIndexedEndpoint.use. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation lam:=(binary TLam). Local Abbreviation srt:=(unary TSort).
Local Abbreviation rn:=rename_term. Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Theorem lambda G Q F T A v r p q root s D C V t U c d w control y srcA body S P R W B result (X:=Settings(dst F T A)P R W B)
 (base:basis G Q F T A(wide v)v r p q root s D C)(depth:derives G(Eq(r 0)(root 0)))(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V))
 (shape:derives G(Eq(r 2)(lam srcA body)))(M:derives G(ready X))(decl:derives G(ArithmeticSelectedDeclarationHead.inputs S(prefixes X)(obs X)))(paid:derives G(bounds Q w))
 (classified:derives G(ty Q(Succ(s 0))(s 1)t U))(formation:derives G(ty(obs X)(Succ(s 0))(s 1)U(srt c)))
 (credit:derives G(Le(r 8)d))(clock:derives G(frame control))(scope:sc G(s 0)(s 3))(raw:val G w(s 0)(s 2)(s 3)U y)
 (go:endpoint G X control(s 0)y d result):derives G result.
Proof.
 pose(observers:=ArithmeticFusedPathDeclarationHead.ready base).
 pose(normal:=ArithmeticDevelopedClassifierNormal.fixed G Q(dst F T A)v(Succ(s 0))(s 1)t U (and_left _ _ _ observers)(and_left _ _ _ (and_right _ _ _ observers))
  (ArithmeticFusedPathDeclarationHead.small base)(ArithmeticFusedPathDeclarationHead.funds base)classified).
 pose(original:=ArithmeticFusedPathDeclarationLambdaSeed.actual_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base point).
 assert(operand:derives G(ty(obs X)(s 0)D(s 3)V))by(do 2 eapply and_left;exact original).
 eapply(ArithmeticFusedPathDeclarationHighStart.at_point G Q F T A v r p q root s D C V t U c d w control y srcA body S P R W B result base depth point shape M decl paid classified formation credit clock scope raw).
 intros J f L z m;cbn zeta;intros actual receipt.
 eapply ArithmeticFusedSelectedIndexedSigned.lambda;
 [take m M ArithmeticSelectedStampLeaves.ready_ren|pose proof(m _ formation)as typ;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in typ;exact typ|
 take m normal ArithmeticHereditaryNormalSyntax.normal_rename|take m operand ArithmeticTypedEnvironmentSyntax.typing_rename|exact actual|exact receipt|
 take m clock ArithmeticParallelPassObservation.frame_rename|exact(ArithmeticFusedSelectedIndexedEndpoint.later _ _ _ _ _ _ _ _ _ m go)].
Qed.
End ArithmeticFusedSelectedIndexedHigh.
Print Assumptions ArithmeticFusedSelectedIndexedHigh.lambda.
