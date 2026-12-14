(** Sign the actual normal replacement lambda at prices observed at a
    selected original application. All required component typings and
    the maximum are derived inside the captured checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticTypedSourcePackets ArithmeticSelectedDeclarationTransport ArithmeticTypingOffsetParameters
 ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening ArithmeticTypingOffsetModels ArithmeticTypedOffsetPrefix ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSourceGrade ArithmeticFusedPathDeclarationMatchedProducts
 ArithmeticSourceBinderOffsets ArithmeticFusedPathDeclarationSelectedCall ArithmeticFusedPathDeclarationAllocation ArithmeticTypedSourceProductTyping ArithmeticLambdaClassifierComponents
 ArithmeticOriginalLambdaArgument ArithmeticLambdaGradeDecoration ArithmeticLambdaCallOrigin ArithmeticMaximumFunctionality ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda
 ArithmeticOriginalApplicationOccurrences ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticDomainSyntax.
Module ArithmeticFusedPathDeclarationLambdaSeed.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation args:=ArithmeticOriginalLambdaArgument.args. Local Abbreviation receipt:=ArithmeticLambdaCallOrigin.input. Local Abbreviation origin:=ArithmeticLambdaCallOrigin.origin.
Local Abbreviation actual:=ArithmeticSourceBinderOffsets.input. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation frame S X:=(ArithmeticSelectedDeclarationHead.inputs S(prefixes X)(obs X)).
Local Abbreviation view:=ArithmeticMaximumFunctionality.view.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let e:=constr:(and_right _ _ _ h)in field e].
Definition actual_at G Q F T A budget v r p q root s D C V (base:H.basis G Q F T A budget v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V)):
 derives G(actual(dst F T A)(s 0)D(s 3)V(r 7)(r 8)).
Proof.
 pose(ready0:=H.ready base). pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready0)))).
 pose(orig:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready0))))).
 pose(st:=and_left _ _ _ (H.physical base)). pose(hit:=and_left _ _ _ (and_right _ _ _ (H.physical base))). pose(w:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (H.physical base)))).
 pose(age:=ArithmeticFusedSymbolicVariableDepth.full _ _ _ _ _ _ _ _ _ (and_left _ _ _ (H.start base))hit).
 pose(box:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ st). pose(bc:=and_left _ _ _ (and_right _ _ _ box)).
 pose(row:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))))).
 pose(cap:=ArithmeticFusedPathDeclarationSourceGrade.amount _ _ _ _ _ _ _ _ ready0(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 3;s 4;s 6]0 row))).
 pose(judg:=ArithmeticProjectedBinderOffsets.interpret G F(r 0)(r 1)(r 2)(r 3)(s 2)D(s 3)V(r 7)(r 8)m orig(and_left _ _ _ point)(ArithmeticCallBounds.forget_successor _ _ _ cap)
 (ArithmeticFusedPathDeclarationMatchedProducts.target_size _ _ _ _ _ _ _ _ _ ready0 w bc)).
 apply and_intro;[exact(and_right _ _ _ (and_right _ _ _ point))|apply and_intro;[apply and_intro|exact(ArithmeticTypingOffsetModels.old_fact _ _ Natural _ m(and_right _ _ _ (and_right _ _ _ orig)))]].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ judg))];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ judg))];eqs.
Qed.
Definition at_components G X n D A t B g gv a i b j
 (mx:derives G(ready X))(data:derives G(actual(obs X)n D(lam A t)(pi A B)g gv))(price:derives G(ranks(obs X)n D A B a i b j)):
 derives G(And(receipt X(args n D A B g gv a i b j)t)(view(Succ i)j gv)).
Proof.
 pose(mq:=and_left _ _ _ mx). pose(fn:=and_left _ _ _ data). pose(t0:=and_left _ _ _ (and_right _ _ _ data)). pose(no:=and_right _ _ _ (and_right _ _ _ data)).
 eapply(ArithmeticLambdaClassifierComponents.at_product G(obs X)n D A t(pi A B)B g gv _ mq(and_right _ _ _ fn)(and_left _ _ _ fn)(and_right _ _ _ t0)(and_left _ _ _ t0)no(eq_reflexivity _ _)).
 intros J f a0 i0 b0 j0 move source;cbn[rename_formula];rewrite ArithmeticLambdaCallOrigin.input_ren,ArithmeticMaximumFunctionality.view_rename.
 pose proof(move _ data)as d0;rewrite ArithmeticSourceBinderOffsets.input_ren,!ArithmeticBinaryConstructors.binary_rename in d0.
 pose proof(move _ price)as exact0;rewrite ArithmeticRankedLookupInterfaces.grades_ren in exact0. pose proof(move _ mx)as m1;rewrite ArithmeticSelectedStampLeaves.ready_ren in m1.
 pose(P:=obs(ren f X)). pose(m0:=and_left _ _ _ m1). pose(comp:=and_left _ _ _ source). pose(l:=and_left _ _ _ exact0). pose(r:=and_right _ _ _ exact0).
 assert(form:derives J(ranks P(rn f n)(rn f D)(rn f A)(rn f B)a0 i0 b0 j0))by(apply and_intro;apply and_intro;field comp).
 pose(agree:=ArithmeticRankedLookupInterfaces.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m0 form exact0(eq_reflexivity _ _)).
 pose(mx0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ comp))).
 assert(total:derives J(fact(syntax_table P)(Succ(syntax_bound P))Maximum[Succ(rn f i);rn f j;rn f gv])).
 {eapply ArithmeticFactTransport.transport;[|exact mx0];repeat first[split|exact tt|apply eq_reflexivity|exact(and_right _ _ _ agree)|apply successor;exact(and_left _ _ _ agree)]. }
 apply and_intro;[|exact(ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (original_model _ _ m0)total)].
 apply and_intro;[apply and_intro;[field d0|apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ d0))|apply and_intro;[|exact(and_right _ _ _ source)]]]|apply and_intro;[exact(and_right _ _ _ (and_left _ _ _ (and_right _ _ _ d0)))|apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ d0)))|field d0]]].
 repeat first[exact total|field l|field r|field comp|apply and_intro].
Qed.
End ArithmeticFusedPathDeclarationLambdaSeed.
Print Assumptions ArithmeticFusedPathDeclarationLambdaSeed.actual_at.
Print Assumptions ArithmeticFusedPathDeclarationLambdaSeed.at_components.
