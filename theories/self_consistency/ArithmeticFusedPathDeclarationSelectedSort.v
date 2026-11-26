(** Formation of the selected declaration survives substitution. Both
    classifier sorts are compared at their actual source typings. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticCapturedBinderRows ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSourceGrade
 ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedPathDeclarationSelected ArithmeticFusedPathDeclarationChildLookup ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicPathInvariant
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicFreshLookup ArithmeticDevelopedRetainedGrades
 ArithmeticSourceModelWitnesses ArithmeticDiscreteOrder ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticTypingFunctionality ArithmeticFusedPathDeclarationSortedNeutral ArithmeticFusedPathDeclarationNeutralVariables ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticFusedPathDeclarationAllocation ArithmeticFusedSymbolicLambdaReturn ArithmeticCapturedInnerReadCases ArithmeticSelectedVariableClassifier ArithmeticTypedSourcePackets.
Module ArithmeticFusedPathDeclarationSelectedSort.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead. Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module P:=ArithmeticFusedPathDeclarationSourcePrefix.ArithmeticFusedPathDeclarationSourcePrefix. Module M:=ArithmeticFusedPathDeclarationSelected.ArithmeticFusedPathDeclarationSelected.
Module S:=ArithmeticFusedPathDeclarationSourceGrade.ArithmeticFusedPathDeclarationSourceGrade.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation srt:=(unary TSort).
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation get Q C k U:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;U]).
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation op:=ArithmeticCapturedBinderRows.row. Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption]. Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Local Opaque iterate.
Definition context_order G Q p q root D0 s D (hit:derives G(path Q p q(vertex root D0)s D)):derives G(Le(root 1)(s 1)).
Proof.
 eapply(ArithmeticFusedSymbolicPathInvariant.travel G Q p q root D0 s D(Le(Var 18)(Var 2))(fun _=>root 1));[constructor|apply reflexive|exact hit|].
 intros J f z E a v m old ed before. change(derives J(Le(rn f(root 1))(z 1)))in before. change(derives J(Le(rn f(root 1))(v 1))).
 assert(extension:derives J(Eq(v 1)(ext(z 1)a)))by(field(and_right _ _ _ ed)).
 eapply right_equality;[apply symmetry;exact extension|eapply transitive;[exact before|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]].
Qed.
Definition before G Q F T A budget r n j C U (ready:derives G(cfg Q F T A budget r))(size:derives G(Le C(normal_bound Q)))
 (prefix:derives G(P.state F(r 0)(r 1)j C n))(mark:derives G(M.tracked Q F(r 3)j C))(lookup:derives G(get Q C j U)):
 derives G(ty(dst F T A)(Succ n)C U(srt(r 7))).
Proof.
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(original:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose(age:=ArithmeticFusedSymbolicVariableDepth.lift G(r 0)j n(Succ j)(Succ n)(and_left _ _ _ prefix)(eq_reflexivity _ _)(eq_reflexivity _ _)).
 pose(limit:=S.amount _ _ _ _ _ _ _ _ ready(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[C;j;U]1 lookup))).
 pose(formed:=S.offset_type G F(r 0)(r 1)(r 3)(r 7)(r 8)(Succ j)C U m(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ original)))
 (and_right _ _ _ (and_right _ _ _ original))(and_right _ _ _ prefix)(M.at_lookup _ _ _ _ _ _ _ mark lookup)limit(P.room _ _ _ _ _ _ _ _ ready size)).
 eapply ArithmeticFactTransport.transport;[|exact formed];eqs.
Qed.
Definition original G Q F T A budget v r p q root s D C U
 (b:H.basis G Q F T A budget v r p q root s D C)(lookup:derives G(get Q(s 1)(s 2)U)):derives G(ty(dst F T A)(Succ(s 0))(s 1)U(srt(r 7))).
Proof.
 pose(ready:=H.ready b). pose(mq:=and_left _ _ _ ready). pose(mz:=and_left _ _ _ (and_right _ _ _ ready)). pose(state:=and_left _ _ _ (H.physical b)).
 pose(hit:=and_left _ _ _ (and_right _ _ _ (H.physical b))). pose(bounds:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ state).
 pose(size:=and_left _ _ _ (and_right _ _ _ bounds)). pose(root_size:=transitive _ _ _ _ (context_order _ _ _ _ _ _ _ _ hit)size).
 pose(pre:=P.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready(and_left _ _ _ (H.start b))(H.cut0 b)(H.ctx b)root_size hit).
 pose(mark:=M.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready(H.cut0 b)(H.ctx b)hit).
 exact(before _ _ _ _ _ _ _ _ _ _ _ ready size pre mark lookup).
Qed.
Definition substituted G Q F T A budget v r p q root s D C U K raw h z
 (b:H.basis G Q F T A budget v r p q root s D C)(lookup:derives G(get Q(s 1)(s 2)U))
 (incK:derives G(inc K(dst F T A)))(out:derives G(op K(s 0)(s 2)(s 3)U raw h z)):derives G(ty(dst F T A)(s 0)D z(srt(r 7))).
Proof.
 pose(ready:=H.ready b). pose(state:=and_left _ _ _ (H.physical b)). pose(hit:=and_left _ _ _ (and_right _ _ _ (H.physical b))).
 pose(bounds:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ state). pose(size:=and_left _ _ _ (and_right _ _ _ bounds)).
 pose(wf:=ArithmeticFusedPathDeclarationSortRanks.wf_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ b).
 pose(known:=ArithmeticFusedPathDeclarationChildLookup.selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready(H.frame b)(H.start b)(H.cut0 b)(H.ctx b)hit wf lookup
 (ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ incK out)).
 pose(site:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready(H.frame b)(H.start b)hit).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ site))wf)|].
 intros J f V m entry;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ site)as p0;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in p0. pose proof(m _ ready)as r0;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in r0.
 pose(canonical:=ArithmeticDevelopedRetainedGrades.at_operand _ _ _ _ _ _ _ _ _ _ _ _ _ r0 (and_left _ _ _ p0)(and_left _ _ _ (and_right _ _ _ p0))(m _ (and_left _ _ _ bounds))(m _ size)entry).
 pose proof(m _ (and_left _ _ _ known))as kz;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in kz.
 pose(live:=and_left _ _ _ (and_right _ _ _ r0)). pose(e:=ArithmeticTypingFunctionality.type_unique J _ _ _ _ _ _ _ _ _ (original_model _ _ live)(normal_model _ _ live)(and_left _ _ _ (and_left _ _ _ canonical))kz).
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ canonical))];eqs.
Qed.
Definition target G Q F T A budget v r p q root s D C U c K raw h z
 (b:H.basis G Q F T A budget v r p q root s D C)(lookup:derives G(get Q(s 1)(s 2)U))(sort0:derives G(ty Q(Succ(s 0))(s 1)U(srt c)))
 (mk:derives G(conditions K))(incK:derives G(inc K(dst F T A)))(out:derives G(op K(s 0)(s 2)(s 3)U raw h z)):derives G(ty(dst F T A)(s 0)D z(srt c)).
Proof.
 pose(mz:=and_left _ _ _ (and_right _ _ _ (H.ready b))). pose(form:=original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b lookup).
 pose(t0:=ArithmeticTypedSourceTransfer.auxiliary G Q(dst F T A)ArithmeticNormalizedProgram.Typing _ (H.inside b)sort0).
 pose(grade:=ArithmeticTypingFunctionality.type_unique G _ _ _ _ (Succ(s 0))(s 1)U(srt(r 7))(srt c)(original_model _ _ mz)(normal_model _ _ mz)form t0).
 pose(at_end:=substituted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b lookup incK out).
 eapply ArithmeticFactTransport.transport;[|exact at_end];eqs.
Qed.
Definition include_compact G Q Z v (mq:derives G(conditions Q))(mz:derives G(conditions Z))(small:derives G(bp Q(iterate 1150 v)))(fund:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius v Z)):
 derives G(inc Q Z).
Proof.
 pose(w:=height_monotone 1150 3413 ltac:(lia) G v). apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mq|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mz|]].
 apply and_intro;eapply transitive;[exact(and_left _ _ _ small)|eapply transitive;[exact w|exact(and_left _ _ _ fund)]|exact(and_right _ _ _ small)|eapply transitive;[exact w|exact(and_right _ _ _ fund)]].
Qed.
Module N:=ArithmeticFusedPathDeclarationSortedNeutral.ArithmeticFusedPathDeclarationSortedNeutral.
Local Abbreviation src:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation var:=(unary TVar). Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation pay:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation raw Q k u a x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;a;x]). Local Abbreviation observer:=ArithmeticFusedPathDeclarationNeutralVariables.observer.
Local Abbreviation ret:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Neutral).
Theorem application G Q F T A v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg g0
 (b:H.basis G Q F T A(ArithmeticFusedPathDeclarationAllocation.wide v)v r p q root s D C)(sm:derives G(cfg Q K T1 A1 v r))(n:derives G(Eq(r 0)(root 0)))(u:derives G(Eq(r 2)(root 3)))
 (fund:derives G(pay Q(dst F T A)))(fq:derives G(frame q))(bounds:derives G(observer q v))
 (orig:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))(rawf:derives G(raw Q(s 2)(s 3)f fl))(rawa:derives G(raw Q(s 2)(s 3)a ar))
 (seen:derives G(ret Q(s 0)fl ar(s 7)(s 8)w))(var_f:derives G(Eq f(var name)))(var_a:derives G(Eq a(var arg)))(end0:derives G(Eq(s 5)(srt g0)))
 (captured:derives G(num Q arg(s 2))):derives G(ty(dst F T A)(s 0)D(s 8)(srt g0)).
Proof.
 pose(at_var:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ orig)))).
 assert(tv:derives G(ty Q(Succ(s 0))(s 1)(var arg)U))by(eapply ArithmeticFactTransport.transport;[|exact at_var];eqs).
 pose(lk:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ (and_left _ _ _ (H.ready b))captured tv)).
 pose(su:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ orig)))).
 eapply(N.application G Q F T A v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg g0 b sm n u fund fq bounds orig rawf rawa seen var_f var_a end0).
 intros J g L y d0 z m ml rate row. pose(step:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
 pose proof(m _ su)as su1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in su1.
 eapply(target _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ step ltac:(take m lk fact_rename)su1 ml);[exact(include_compact _ _ _ _ ml (and_left _ _ _ (and_right _ _ _ (H.ready step)))rate(H.funds step))|exact row].
Qed.
End ArithmeticFusedPathDeclarationSelectedSort.
Print Assumptions ArithmeticFusedPathDeclarationSelectedSort.target.
Print Assumptions ArithmeticFusedPathDeclarationSelectedSort.application.
