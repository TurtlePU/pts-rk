(** Carry the calibrated pair from any retained source lambda, across
    its indexed substitution and the boundary of a real firing. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTreeDeductions ArithmeticRankedRedexCases ArithmeticRankedRedexProgram
 ArithmeticRankedLookupInterfaces ArithmeticRankStampWitness ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticSelectedStampWitness
 ArithmeticFusedPathDeclarationNestedFunding ArithmeticFusedSelectedIndexedActivation ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceBinderAction
 ArithmeticFusedPathDeclarationNestedLocated ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyRoot
 ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticFusedOccurrenceCopyFlow
 ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedPathDeclarationNestedReturn.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation state:=ArithmeticFusedPathDeclarationNestedFunding.basis. Local Abbreviation inp:=ArithmeticFusedSelectedIndexedActivation.contents.
Local Abbreviation rank:=ArithmeticRankedRedexCases.entry. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps.
Local Abbreviation before:=ArithmeticFusedOccurrenceCopyFlow.before. Local Abbreviation after:=ArithmeticFusedOccurrenceCopyFlow.after. Local Abbreviation observer:=ArithmeticFusedOccurrenceCopyFlow.observer.
Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyFlow.mark. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Lemma read_ren p n t l i j f:rename_formula f(read0(pars p)n t l i j)=read0(pars(rr f p))(rn f n)(rn f t)(rn f l)(rn f i)(rn f j).
Proof. rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren;apply ArithmeticFusedOccurrenceCopyInterface.reading_ext;intros [|[|[|k]]];first[apply ArithmeticUniformStampObservers.rank_ren|reflexivity]. Qed.
Theorem at_shape G X Z P w p A B h0 N E b c n x D t l u m U V a i z j g h d out hf L v
 (S:state G X Z P w p A B h0)(src0:derives G(inp X Z P w N E b c n x(lam D t)l u m(pi U V)g h))
 (expect:derives G(grades(obs X)N E U V a i z j))(target:derives G(rank(pars p)d n u m out hf))(eq:derives G(Eq u(lam L v))):
 derives G(read0(pars p)n u m i j).
Proof.
 pose(mp:=ArithmeticFusedPathDeclarationNestedFunding.physical _ _ _ _ _ _ _ _ _ S).
 eapply(ArithmeticRankedRedexCases.invert G(pars p)d n u m out hf _ mp target).
 intros K f mv k s room ed en et el eg eh law kids.
 pose proof(mv _ eq)as visible;cbn[rename_formula]in visible;rewrite ArithmeticBinaryConstructors.binary_rename in visible.
 pose(same:=transitivity _ _ _ _ et visible);destruct k as [[]|[]|[]];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact same];discriminate].
 rewrite read_ren;pose(Y:=ren f X);pose(pp:=rr f p);pose(Pf:=rp f P);pose(ww:=rr f w).
 pose(st:=ArithmeticFusedPathDeclarationNestedFunding.lift _ _ _ _ _ _ _ _ _ K f mv S).
 pose proof(mv _ src0)as node;rewrite ArithmeticFusedSelectedIndexedActivation.contents_ren,!ArithmeticBinaryConstructors.binary_rename in node.
 pose proof(mv _ expect)as price;rewrite ArithmeticRankedLookupInterfaces.grades_ren in price.
 pose(loc:=ArithmeticFusedSelectedIndexedActivation.physical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ et)(symmetry _ _ _ el)node).
 assert(ann:derives K(rank(pars pp)(s 0)(rn f n)(s 2)(s 4)(s 6)(s 8)))by(eapply ArithmeticFactTransport.transport;[|exact(fst kids)];repeat first[split|apply eq_reflexivity|exact tt|exact en]).
 assert(body:derives K(rank(pars pp)(s 0)(Succ(rn f n))(s 3)(s 5)(s 7)(s 9)))by(eapply ArithmeticFactTransport.transport;[|exact(snd kids)];repeat first[split|apply eq_reflexivity|exact tt|apply successor;exact en]).
 pose(cost:=ArithmeticFusedPathDeclarationNestedLocated.prices K Y(rn f Z)Pf ww pp(rr f A)(rn f B)(rn f h0)(rn f N)(rn f E)(rn f b)(rn f c)(rn f n)(rn f x)
 (rn f D)(rn f t)(rn f l)(s 2)(s 3)(s 4)(s 5)(s 11)(s 10)(rn f U)(rn f V)(rn f a)(rn f i)(rn f z)(rn f j)(rn f g)(rn f h)(s 0)(s 7)(s 9)st loc price body).
 eapply(ArithmeticFusedOccurrenceCopyRoot.point K true(pars pp)(rn f n)(lam(s 2)(s 3))_(rn f u)(rn f m)(rn f i)(rn f j)(symmetry _ _ _ et)(symmetry _ _ _ el)).
 exact(ArithmeticFusedOccurrenceCopyCanonicalQuery.write_at K pp(rn f n)(s 2)(s 3)(s 11)(s 10)(s 4)(s 5)(s 0)(s 6)(s 8)(s 7)(s 9)(rn f i)(rn f j)
 (ltac:(unfold pp;rewrite <-ArithmeticUniformStampObservers.rank_ren;apply room;cbn;lia))ann body(symmetry _ _ _ (and_left _ _ _ cost))(symmetry _ _ _ (and_right _ _ _ cost))).
Qed.
Theorem copied G X Z P w p A B h0 N E b c n x D t l u m U V a i z j g h d out hf
 (S:state G X Z P w p A B h0)(src0:derives G(inp X Z P w N E b c n x(lam D t)l u m(pi U V)g h))
 (expect:derives G(grades(obs X)N E U V a i z j))(target:derives G(rank(pars p)d n u m out hf)):
 derives G(read0(pars p)n u m i j).
Proof.
 pose(pos:=and_right _ _ _ (and_left _ _ _ src0));pose(raw:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pos))).
 eapply(ArithmeticOccurrenceBinderAction.raw G(box w)c x D t u _ (ArithmeticFusedPathDeclarationNestedFunding.copy _ _ _ _ _ _ _ _ _ S)raw).
 intros K f L v sh mv eq _ _ _;rewrite read_ren.
 pose proof(mv _ src0)as node;rewrite ArithmeticFusedSelectedIndexedActivation.contents_ren,!ArithmeticBinaryConstructors.binary_rename in node.
 pose proof(mv _ expect)as price;rewrite ArithmeticRankedLookupInterfaces.grades_ren in price.
 pose proof(mv _ target)as row;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren in row.
 exact(at_shape K(ren f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rr f A)(rn f B)(rn f h0)(rn f N)(rn f E)(rn f b)(rn f c)(rn f n)(rn f x)
 (rn f D)(rn f t)(rn f l)(rn f u)(rn f m)(rn f U)(rn f V)(rn f a)(rn f i)(rn f z)(rn f j)(rn f g)(rn f h)(rn f d)(rn f out)(rn f hf)L v
 (ArithmeticFusedPathDeclarationNestedFunding.lift _ _ _ _ _ _ _ _ _ K f mv S)node price row eq).
Qed.
Theorem at_firing G X Z P w p A B h0 N E b c n x D t l u m U V a i z j g h d out hf fp
 (S:state G X Z P w p A B h0)(src0:derives G(inp X Z P w N E b c n x(lam D t)l u m(pi U V)g h))
 (expect:derives G(grades(obs X)N E U V a i z j))(target:derives G(rank(pars p)d n u m out hf))
 (F:ArithmeticFusedOccurrenceCopyFlow.firing G fp)
 (pass:derives G(keeps(observer F)(Succ(before F 1))u m(after F 3)(after F 11)))
 (step:derives G(ArithmeticUniformSweepBeta.post(observer F)(before F)(after F)(ArithmeticFusedOccurrenceCopyFlow.price F)(mark F)(ArithmeticFusedOccurrenceCopyFlow.flag G fp F))):
 derives G(read0(pars(observer F))(before F 1)(after F 9)(mark F)i j).
Proof.
 pose(initial:=copied G X Z P w p A B h0 N E b c n x D t l u m U V a i z j g h d out hf S src0 expect target).
 pose(mp:=ArithmeticFusedPathDeclarationNestedFunding.physical _ _ _ _ _ _ _ _ _ S).
 pose(endp:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ (ArithmeticFusedOccurrenceCopyFlow.frame F)).
 pose(body:=ArithmeticFusedOccurrenceCopyInterface.sweep G(pars p)(observer F)n(Succ(before F 1))u m(after F 3)(after F 11)i j mp endp initial pass).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.at_copy G fp(pars(observer F))F(Succ(before F 1))i j(and_left _ _ _ (and_right _ _ _ endp))body step).
Qed.
End ArithmeticFusedPathDeclarationNestedReturn.
Print Assumptions ArithmeticFusedPathDeclarationNestedReturn.copied.
Print Assumptions ArithmeticFusedPathDeclarationNestedReturn.at_firing.
