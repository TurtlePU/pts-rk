(** The normalized application rule itself funds the two component
    formations of a product-valued codomain in its binder context. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticNormalizedApplicationOrigin ArithmeticRankedLookupInterfaces
 ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationRootProduct ArithmeticDevelopedReadbackAgreement ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticFusedSelectedResultOriginal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Ltac get h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in get a].
Local Ltac eqs:=repeat first[split|exact tt|assumption|apply eq_reflexivity].
Local Ltac carry m h law:=let z:=fresh in pose proof(m _ h)as z;rewrite law in z;exact z.
Definition members G Q P n D V W T result (mq:derives G(conditions Q))(mp:derives G(conditions P))(ts:derives G(ty Q n D(pi V W)T))(ns:derives G(nf P n(pi V W)))
 (use:forall J f K a i b j,mv G J f->derives J(models K)->derives J(ranks K(rn f n)(rn f D)(rn f V)(rn f W)a i b j)->derives J(rename_formula f result)):derives G result.
Proof.
 eapply(ArithmeticDevelopedReadbackAgreement.together G Q P Zero result mq mp);intros J f K m mk iq ip _.
 pose proof(m _ ns)as normal;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in normal.
 pose proof(m _ ts)as form;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in form.
 eapply(ArithmeticFusedPathDeclarationRootProduct.members J K(rn f n)(rn f D)(rn f V)(rn f W)(rn f T)(rename_formula f result)(ArithmeticTypedSourceTransfer.joint _ _ mk)
 (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ ip normal)
 (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ iq form)).
 intros H g a i b j more pair;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in pair.
 eapply(use H _ (rename_parameters g K)a i b j(join _ _ _ _ _ m more));[apply ArithmeticTypedSourceTransfer.joint;carry more mk conditions_rename|exact pair].
Qed.
Theorem at_application G X n D f a T o V W result (M:derives G(ready X))(origin:derives G(orig X n D f a T o))(e:derives G(Eq(o 1)(pi V W)))
 (use:forall J h P c i b j,mv G J h->derives J(models P)->derives J(ranks P(Succ(rn h n))(xt(rn h D)(rn h(o 0)))(rn h V)(rn h W)c i b j)->derives J(rename_formula h result)):derives G result.
Proof.
 pose(Q:=obs X);pose(mq:=and_left _ _ _ M);pose(s:=and_left _ _ _ (and_right _ _ _ origin)).
 assert(typed:derives G(ty Q n D f(pi(o 0)(o 1))))by get s.
 assert(form:derives G(ty Q(Succ n)(xt D(o 0))(pi V W)(srt(o 4)))).
 {assert(t:derives G(ty Q(Succ n)(xt D(o 0))(o 1)(srt(o 4))))by get s;eapply ArithmeticFactTransport.transport;[|exact t];eqs. }
 eapply(ArithmeticFusedPathDeclarationProductSource.normals G Q n D f(o 0)(o 1)result mq typed);intros J h P m mp _ nb.
 pose proof(m _ e)as shape;cbn [rename_formula] in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 assert(nn:derives J(nf P(Succ(rn h n))(pi(rn h V)(rn h W))))by(eapply ArithmeticFactTransport.transport;[|exact nb];eqs).
 pose proof(m _ form)as ff;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in ff.
 eapply(members J(rename_parameters h Q)P(Succ(rn h n))(xt(rn h D)(rn h(o 0)))(rn h V)(rn h W)(srt(rn h(o 4)))(rename_formula h result)ltac:(carry m mq conditions_rename)mp ff nn).
 intros K z R c i b j more mr pair;rewrite ArithmeticDomainSyntax.rename_formula_comp;cbn [rename_term] in pair;rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in pair.
 exact(use K _ R c i b j(join _ _ _ _ _ m more)mr pair).
Qed.
End ArithmeticFusedSelectedResultOriginal.
Print Assumptions ArithmeticFusedSelectedResultOriginal.at_application.
