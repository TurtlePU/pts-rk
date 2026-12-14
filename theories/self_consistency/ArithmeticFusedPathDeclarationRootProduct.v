(** The source checker of a typed offset only needs its actual syntax
    and normal tables to expose both component typings of a normal
    product. Grade comparisons may use two independent observers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticRankedLookupInterfaces ArithmeticGreedyClassifierGrades ArithmeticRankStampVariableGrade ArithmeticSourceModelWitnesses ArithmeticTypedSourceTransfer ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTypingInversion ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticNormalReadIdentity ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticFusedPathDeclarationRootProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models. Local Abbreviation fp:=ArithmeticGreedyClassifierGrades.footprint.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition members G Q n D A B T X (model:derives G(models Q))(normal:derives G(nf Q n(pi A B)))(form:derives G(ty Q n D(pi A B)T))
 (use:forall J f a i b j,mv G J f->derives J(ranks(rename_parameters f Q)(rn f n)(rn f D)(rn f A)(rn f B)a i b j)->derives J(rename_formula f X)):derives G X.
Proof.
 pose(mn:=and_right _ _ _ model).
 pose(norm:=and_left _ _ _ (ArithmeticNormalViews.node_children _ ArithmeticBinaryConstructors.PiNode _ _ _ _ _ _ _ _ mn
 (ArithmeticNormalAtomicView.normal_atomic _ TPi _ _ _ _ _ _ _ ltac:(discriminate)mn normal))).
 eapply ArithmeticRelativeHornCases.run;[|exact(ArithmeticTypingInversion.typing_invert G TPi _ _ _ _ _ n D _ T mn form)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise. pose(f:=fun i=>12+i). pose(P:=rename_parameters f Q).
 match goal with |-derives (?F::?K) _=>pose(J:=F::K);pose(m:=ArithmeticSourceModelWitnesses.under_block 12 G(normal_bound Q)F);pose(actual:=here K F)end.
 pose(xs:=[n;D;pi A B;T]). pose(args:=ArithmeticRelativeHornArguments.argument J typing_product (syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(slot Typing)[Var 0;Var 1;pi(Var 2)(Var 3);srt(Var 10)]xs).
 pose(en:=args 0 eq_refl actual). pose(ec:=args 1 eq_refl actual). pose proof(args 2 eq_refl actual)as subj.
 cbn[nth xs]in subj;unfold ArithmeticClauseFormula.up in subj;rewrite ArithmeticBinaryConstructors.binary_rename in subj.
 pose(dom:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ subj). pose(cod:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ subj).
 pose(rec:=ArithmeticRelativeHornArguments.recursive_premise J typing_product(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(query Typing xs)).
 pose(ext:=ArithmeticRelativeHornArguments.external_premise J typing_product(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(query Typing xs)).
 pose(ta:=rec 0(slot Typing)[Var 0;Var 1;Var 2;srt(Var 6)]ltac:(cbn;lia)eq_refl actual). pose(tb:=rec 2(slot Typing)[Succ(Var 0);xt(Var 1)(Var 4);Var 3;srt(Var 8)]ltac:(cbn;lia)eq_refl actual).
 pose(row:=rec 1(slot ReadN)[Var 0;Var 2;Var 5;Var 4]ltac:(cbn;lia)eq_refl actual).
 pose(na:=ext 0 Natural[Var 6;Var 7]ltac:(cbn;lia)eq_refl actual). pose(nb:=ext 1 Natural[Var 8;Var 9]ltac:(cbn;lia)eq_refl actual).
 pose proof(m (nf Q n A) norm)as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nf0. pose proof(m _ model)as mp;rewrite ArithmeticTypedSourceTransfer.models_rename in mp.
 assert(out:derives J(Eq(rn f A)(Var 4))).
 {eapply(ArithmeticNormalReadIdentity.readback_identity _ true _ _ _ _ (rn f n)(rn f A)(Var 5)(Var 4)(and_right _ _ _ mp)nf0);eapply ArithmeticFactTransport.transport;[|exact row];eqs. }
 eapply(use J f(Var 6)(Var 7)(Var 8)(Var 9)m). apply and_intro;apply and_intro;[|exact na| |exact nb].
 - eapply ArithmeticFactTransport.transport;[|exact ta];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact tb];repeat first[split|exact tt|apply eq_reflexivity|assumption|apply successor;exact en|apply ArithmeticBinaryConstructors.binary_equal;[exact ec|apply symmetry;exact out]].
Qed.
Definition retime G Q n m D A B a i b j (e:derives G(Eq n m))(h:derives G(ranks Q n D A B a i b j)):derives G(ranks Q m D A B a i b j).
Proof.
 pose(l:=and_left _ _ _ h). pose(r:=and_right _ _ _ h). apply and_intro;apply and_intro;[|exact(and_right _ _ _ l)| |exact(and_right _ _ _ r)].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ l)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ r)];repeat first[split|exact tt|apply eq_reflexivity|apply successor;exact e].
Qed.
Definition compare G P Q n D A B a i b j c x d y (mp:derives G(models P))(mq:derives G(models Q))
 (l:derives G(ranks P n D A B a i b j))(r:derives G(ranks Q n D A B c x d y)):derives G(And(Eq i x)(Eq j y)).
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(Add(fp P)(fp Q)));intros K f R T U H m _ _ _ _ big.
 pose proof(m _ mp)as mm;rewrite ArithmeticTypedSourceTransfer.models_rename in mm. pose proof(m _ mq)as nn;rewrite ArithmeticTypedSourceTransfer.models_rename in nn.
 pose(il:=ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ mm big(ArithmeticAdditionCancellation.extend_right K _ _)).
 pose(ir:=ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ nn big(ArithmeticDigitBounds.extend_left K _ _)).
 pose proof(m _ l)as ll;rewrite ArithmeticRankedLookupInterfaces.grades_ren in ll. pose proof(m _ r)as rr;rewrite ArithmeticRankedLookupInterfaces.grades_ren in rr.
 cbn[rename_formula];eapply ArithmeticRankedLookupInterfaces.compare;[exact big|exact(ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ il ll)|exact(ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ ir rr)|apply eq_reflexivity].
Qed.
End ArithmeticFusedPathDeclarationRootProduct.
Print Assumptions ArithmeticFusedPathDeclarationRootProduct.members.
Print Assumptions ArithmeticFusedPathDeclarationRootProduct.compare.
