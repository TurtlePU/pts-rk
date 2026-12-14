(** The identity body's variable typing supplies the shift between its
    two classifier components. That shift survives arbitrary many-place
    weakening of the product, including the extra cutoff in its codomain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer
 ArithmeticTypedEnvironmentSyntax ArithmeticSelectedVariableClassifier ArithmeticFusedZeroHead ArithmeticBinaryConstructors ArithmeticTypedLambdaBody ArithmeticRankedLookupInterfaces
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetOrigin ArithmeticOffsetLookupOperations
 ArithmeticSelectedDeclarationTransport ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductTransport ArithmeticFusedPathDeclarationProjectionReturn
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves.
Module ArithmeticFusedPathDeclarationProjectionOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs). Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation cond:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Definition identity G Q n D L t a A B(m:derives G(conditions Q))(typed:derives G(ty Q n D(lam L t)(pi A B)))(normal:derives G(nf Q n(lam L t)))
 (body:derives G(Eq t(var a)))(zero0:derives G(raw Q Natural[a;Zero])):derives G(raw Q Shift[Zero;A;B]).
Proof.
 pose(N:=ArithmeticFusedZeroHead.first G Q ArithmeticBinaryConstructors.LamNode n L t m normal).
 pose(fields:=ArithmeticTypedLambdaBody.body G _ _ _ _ n D L t A B(normal_model _ _ m)N typed).
 assert(ty0:derives G(ty Q(Succ n)(xt D A)(var a)B))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ fields)];repeat first[split|exact tt|apply eq_reflexivity|assumption]).
 exact(ArithmeticSelectedVariableClassifier.variable_shift G Q n D A a B m zero0 ty0).
Qed.
Definition transport G F n D d A B U V a i b j (mf:derives G(cond F))(room:derives G(Le d(O.amount F)))
 (ranks:derives G(grades(src F)n D A B a i b j))(old:derives G(raw(src F)Shift[Zero;A;B]))(op:derives G(off F Zero d(pi A B)(pi U V))):
 derives G(raw(dst F)Shift[Zero;U;V]).
Proof.
 pose(parts:=ArithmeticFusedPathDeclarationProductTransport.children G F Zero d A B U V mf op).
 pose(sc:=ArithmeticTypingOffsetCarrier.typed_subject G F n D A(srt a)mf(and_left _ _ _ (and_left _ _ _ ranks))).
 pose(sb:=ArithmeticTypingOffsetCarrier.typed_subject G F(Succ n)(xt D A)B(srt b)mf(and_left _ _ _ (and_right _ _ _ ranks))).
 eapply(ArithmeticOffsetLookupOperations.shift G(O.substitutions F)(O.scope_bound F)(O.scope_table F)(O.out_bound F)(O.out_original F)n Zero d A B U V).
 - exact(ArithmeticTypingOffsetModels.lookup_ready _ _ mf).
 - apply zero.
 - exact(transitive _ _ _ _ room(ArithmeticTypingOffsetModels.amount_input_bound _ _ mf)).
 - exact(ArithmeticTypingOffsetModels.scope_input_fact _ _ _ _ mf sc).
 - exact(ArithmeticTypingOffsetModels.scope_input_fact _ _ _ _ mf sb).
 - exact(ArithmeticTypingOffsetModels.old_scope_fact _ _ _ _ mf old).
 - exact(and_left _ _ _ parts).
 - exact(and_right _ _ _ parts).
Qed.
Theorem after_offset G X F n D d A B o f x N E T a i b j(m:derives G(ready X))(mf:derives G(cond F))(room:derives G(Le d(O.amount F)))
 (ranks:derives G(grades(src F)n D A B a i b j))(old:derives G(raw(src F)Shift[Zero;A;B]))
 (op:derives G(off F Zero d(pi A B)(pi(o 0)(o 1))))(site:derives G(orig X N E f x T o)):derives G(Eq(o 0)T).
Proof. eapply ArithmeticFusedPathDeclarationProjectionReturn.classified;[exact m|exact site|exact(ArithmeticTypingOffsetModels.target_original _ _ mf)|exact(transport _ _ _ _ _ _ _ _ _ _ _ _ _ mf room ranks old op)]. Qed.
End ArithmeticFusedPathDeclarationProjectionOrigin.
Print Assumptions ArithmeticFusedPathDeclarationProjectionOrigin.identity.
Print Assumptions ArithmeticFusedPathDeclarationProjectionOrigin.after_offset.
