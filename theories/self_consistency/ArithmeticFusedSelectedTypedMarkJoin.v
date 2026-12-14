(** Join the two recursively typed child marks and the original source
    typing at precisely the same parent decoration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampBranches
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalSetup ArithmeticSelectedDeclarationHead ArithmeticApplicationGradeDecoration
 ArithmeticSelectedStampJoins ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedSpineJoin ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkRules
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypingShiftSetup.
Module ArithmeticFusedSelectedTypedMarkJoin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticFusedSelectedTypedMarkWitness.ArithmeticFusedSelectedTypedMarkWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation model:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation inp S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1(prefixes X)(obs X)). Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation btag:=ArithmeticSelectedStampBranches.btag. Local Abbreviation top:=ArithmeticSelectedStampBranches.root. Local Abbreviation W:=ArithmeticRankStampWitness.width.
Definition pair G X Z n D x T i m E y U j result (L:derives G(output X Z n D x T i))(R:derives G(output X Z m E y U j))
 (go:forall K f l h r z,mv G K f->derives K(signed(ren f X)(rn f Z)(rn f n)(rn f D)(rn f x)(rn f T)(rn f i)l h)->
 derives K(signed(ren f X)(rn f Z)(rn f m)(rn f E)(rn f y)(rn f U)(rn f j)r z)->derives K(rename_formula f result)):derives G result.
Proof.
 eapply open_row;[exact L|];intros K f l h move left;pose proof(move _ R)as r0;rewrite output_ren in r0.
 eapply open_row;[exact r0|];intros J g r z mg right;pose proof(mg _ left)as l0;rewrite signed_ren,ren_comp in l0;repeat rewrite rename_term_comp in l0.
 rewrite ren_comp in right;repeat rewrite rename_term_comp in right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(go J(fun a=>g(f a))(rn g l)(rn g h)r z);[intros B e;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mg _ (move _ e))|exact l0|exact right].
Qed.
Theorem application G X Z n D f x T o (M:derives G(ready X))(graph:derives G(model X Z))(O:derives G(original X n D f x T o))
 (L:derives G(output X Z n D f(pi(o 0)(o 1))(o 9)))(R:derives G(output X Z n D x(o 0)(o 3))):
 derives G(output X Z n D(app f x)T(o 5)).
Proof.
 eapply pair;[exact L|exact R|];intros J k l h r z mk left right;rewrite output_ren,ArithmeticBinaryConstructors.binary_rename in *.
 pose proof(mk _ O)as o0;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in o0;pose proof(mk _ M)as m0;rewrite ArithmeticSelectedStampLeaves.ready_ren in m0.
 pose(src:=rr k o);pose(a:=ArithmeticFusedSelectedSpineJoin.labels src l h r z);pose(Y:=ren k X).
 assert(ex:derives J(original Y(rn k n)(rn k D)(rn k f)(rn k x)(rn k T)a)).
 { apply and_intro;[eapply and_left;exact o0|apply and_intro;[eapply and_left;eapply and_right;exact o0|]].
   eapply(ArithmeticApplicationGradeDecoration.label J Y(rn k n)(rn k D)(rn k f)(rn k x)(rn k T)(src 0)(src 1)(src 2)(src 3)(src 4)(src 5)(src 9)l h r z);
    [exact m0|eapply and_left;exact o0|eapply and_left;do 2 eapply and_right;exact o0|eapply and_left;exact left|eapply and_left;exact right]. }
 eapply close;apply and_intro;[eapply and_left;eapply and_right;do 2 eapply and_right;exact ex|].
 eapply ArithmeticFusedSelectedTypedMarkRules.application;[pose proof(mk _ graph)as z0;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in z0;exact z0|
 exact ex|eapply and_right;exact left|eapply and_right;exact right].
Qed.
Theorem binder_at G X S1 Z bit n D A t V T z i g j c l h r b
 (M:derives G(ready X))(F:derives G(inp S1 X))(graph:derives G(model X Z))(TY:derives G(ty(obs X)n D(binary(btag bit)A t)T))
 (normal:derives G(nf(obs X)n A))(S0:derives G(sorted(obs X)n D A z i))(CT:derives G(ty(obs X)(Succ n)(xt D A)t V))
 (BI:derives G(Le i(W(obs X))))(BG:derives G(Le g(W(obs X))))
 (L:derives G(signed X Z n D A(sort z)Zero l h))(R:derives G(signed X Z(Succ n)(xt D A)t V j r b))
 (BD:derives G(if bit then And(Le(Succ i)g)(Le j g) else Eq Zero Zero))
 (cod:derives G(if bit then And(Eq T(pi A V))(sorted(obs X)(Succ n)(xt D A)V c j) else Eq Zero Zero)):
 derives G(output X Z n D(binary(btag bit)A t)T(top bit g)).
Proof.
 pose(P:=ArithmeticSelectedStampBranches.binder_at G X S1 bit n D A t A V T g i z l r Zero j h b M F TY normal S0 CT BI BG(and_left _ _ _ L)(and_left _ _ _ R)BD).
 eapply close;apply and_intro;[exact P|].
 eapply(ArithmeticFusedSelectedTypedMarkRules.binder G X Z bit n D A t T V z i g l r _ c j b);
 [exact graph|exact TY|exact S0|exact CT|eapply and_right;exact L|eapply and_right;exact R|exact P|].
 destruct bit;[apply and_intro;[exact(and_left _ _ _ cod)|apply and_intro;[exact(and_right _ _ _ cod)|exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ R))))]]|exact cod].
Qed.
Theorem binder G X S1 Z bit n D A t V T z i g j c
 (M:derives G(ready X))(F:derives G(inp S1 X))(graph:derives G(model X Z))(TY:derives G(ty(obs X)n D(binary(btag bit)A t)T))
 (normal:derives G(nf(obs X)n A))(S0:derives G(sorted(obs X)n D A z i))(CT:derives G(ty(obs X)(Succ n)(xt D A)t V))
 (BI:derives G(Le i(W(obs X))))(BG:derives G(Le g(W(obs X))))
 (L:derives G(output X Z n D A(sort z)Zero))(R:derives G(output X Z(Succ n)(xt D A)t V j))
 (BD:derives G(if bit then And(Le(Succ i)g)(Le j g) else Eq Zero Zero))
 (cod:derives G(if bit then And(Eq T(pi A V))(sorted(obs X)(Succ n)(xt D A)V c j) else Eq Zero Zero)):
 derives G(output X Z n D(binary(btag bit)A t)T(top bit g)).
Proof.
 eapply pair;[exact L|exact R|];intros J f l h r b mv0 left right;rewrite output_ren,ArithmeticBinaryConstructors.binary_rename.
 rewrite ArithmeticBinaryConstructors.binary_rename in right;rewrite ArithmeticArgumentPruning.unary_rename in left.
 destruct bit;[eapply(binder_at J(ren f X)(ArithmeticTypingShiftSetup.rename_parameters f S1)(rn f Z)true (rn f n)(rn f D)(rn f A)(rn f t)(rn f V)(rn f T)(rn f z)(rn f i)(rn f g)(rn f j)(rn f c)l h r b)|eapply(binder_at J(ren f X)(ArithmeticTypingShiftSetup.rename_parameters f S1)(rn f Z)false (rn f n)(rn f D)(rn f A)(rn f t)(rn f V)(rn f T)(rn f z)(rn f i)(rn f g)(rn f j)(rn f c)l h r b)];
 first[let v:=fresh in pose proof(mv0 _ M)as v;rewrite ArithmeticSelectedStampLeaves.ready_ren in v;exact v|
 let v:=fresh in pose proof(mv0 _ F)as v;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in v;exact v|
 let v:=fresh in pose proof(mv0 _ graph)as v;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in v;exact v|
 let v:=fresh in pose proof(mv0 _ TY)as v;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in v;exact v|
 let v:=fresh in pose proof(mv0 _ normal)as v;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in v;exact v|
 let v:=fresh in pose proof(mv0 _ S0)as v;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in v;exact v|
 let v:=fresh in pose proof(mv0 _ CT)as v;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in v;exact v|
 exact(mv0 _ BI)|exact(mv0 _ BG)|exact left|exact right|exact(mv0 _ BD)|exact(mv0 _ cod)|
 let v:=fresh in pose proof(mv0 _ cod)as v;cbn [rename_formula]in v;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in v;exact v].
Qed.
End ArithmeticFusedSelectedTypedMarkJoin.
Print Assumptions ArithmeticFusedSelectedTypedMarkJoin.application.
Print Assumptions ArithmeticFusedSelectedTypedMarkJoin.binder.
