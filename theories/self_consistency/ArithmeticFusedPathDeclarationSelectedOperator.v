(** At a neutral physical use of a captured operator, its original and
    returned product classifiers have the same exact grade. At a sort
    result this recovers any hidden domain, including application terms. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticCapturedBinderRows ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSelectedSort ArithmeticFusedPathDeclarationProductSuccessor
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationSortedNeutral ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedPathDeclarationAllocation ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedPathDeclarationNeutralVariables ArithmeticFusedPathDeclarationNeutral ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicTargetWindow ArithmeticDevelopedRetainedGrades ArithmeticDevelopedNormalDigit
 ArithmeticSelectedVariableClassifier ArithmeticSubstitutionVariableValues ArithmeticProjectedRawInput ArithmeticFusedSymbolicReachedSort ArithmeticCapturedInnerReadCases
 ArithmeticSourceModelWitnesses ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTermTowerBounds ArithmeticTypingFunctionality.
Module ArithmeticFusedPathDeclarationSelectedOperator.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead. Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module V:=ArithmeticFusedPathDeclarationNeutralVariables.ArithmeticFusedPathDeclarationNeutralVariables. Module S:=ArithmeticFusedPathDeclarationSortRanks.ArithmeticFusedPathDeclarationSortRanks.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar). Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read. Local Abbreviation op:=ArithmeticCapturedBinderRows.row. Local Abbreviation src:=ArithmeticFusedPathDeclarationApplicationSource.fields.
Local Abbreviation raw Q k u a x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;a;x]). Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation pay:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ret:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Neutral).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption]. Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Definition physical G Q F T A budget v r p q root s D C f rawf h z Y name (b:H.basis G Q F T A budget v r p q root s D C)
 (seen:derives G(op Q(s 0)(s 2)(s 3)f rawf h z))(shape:derives G(Eq f(var name)))(hit_var:derives G(num Q name(s 2)))(z_type:derives G(ty(dst F T A)(s 0)D z Y)):
 derives G(ty(dst F T A)(s 0)D Y(srt(r 7))).
Proof.
 pose(ready:=H.ready b). pose(mq:=and_left _ _ _ ready). pose(state:=and_left _ _ _ (H.physical b)). pose(hit:=and_left _ _ _ (and_right _ _ _ (H.physical b))).
 pose(bounds:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ state). pose(size:=and_left _ _ _ (and_right _ _ _ bounds)).
 assert(sub0:derives G(raw Q(s 2)(s 3)(var name)rawf))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ seen)];eqs).
 pose(eq0:=ArithmeticSubstitutionVariableValues.selected_value G _ _ (s 2)(s 3)name rawf(original_model _ _ mq)hit_var sub0).
 assert(read:derives G(rd Q(s 0)(s 3)h z))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ seen)];eqs).
 pose(wf:=S.wf_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ b). pose(site:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready(H.frame b)(H.start b)hit).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ site))wf)|].
 intros J g W m entry;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ site)as p0;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in p0. pose proof(m _ ready)as r0;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in r0.
 pose(ops:=ArithmeticDevelopedRetainedGrades.at_operand _ _ _ _ _ _ _ _ _ _ _ _ _ r0(and_left _ _ _ p0)(and_left _ _ _ (and_right _ _ _ p0))(m _ (and_left _ _ _ bounds))(m _ size)entry).
 pose(live:=and_left _ _ _ (and_right _ _ _ r0)). pose(known:=and_left _ _ _ ops).
 pose(end0:=ArithmeticDevelopedNormalDigit.identity _ _ _ _ _ _ _ live(and_left _ _ _ r0)(and_right _ _ _ known)ltac:(take m read ArithmeticTypedSourcePackets.read_rename)).
 pose proof(m _ z_type)as out;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in out. pose(Z:=dst(O.rename_parameters g F)(rn g T)(rn g A)).
 assert(tt0:derives J(ty Z(rn g(s 0))(rn g D)(rn g z)W))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ known)];eqs).
 pose(e:=ArithmeticTypingFunctionality.type_unique J _ _ _ _ _ _ _ _ _ (original_model _ _ live)(normal_model _ _ live)tt0 out).
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ ops))];eqs.
Qed.
Definition ranks G Q F T A budget v r p q root s D C K j f a U B c cv d dv x hc ha fl hf fn name g0 ur dr dh na br db nb
 (b:H.basis G Q F T A budget v r p q root s D C)(orig:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))
 (subject:derives G(op Q(s 0)(s 2)(s 3)f fl hf fn))(lit:derives G(Eq f(var name)))(hit:derives G(num Q name(s 2)))(shape:derives G(Eq B(srt g0)))
 (mk:derives G(conditions K))(size:derives G(bp K(iterate 1150 v)))(ft:derives G(ty(dst F T A)(s 0)D fn(pi na nb)))
 (first:derives G(op K(s 0)(s 2)(s 3)U dr dh na))(second:derives G(op K(Succ(s 0))(Succ(s 2))ur B br db nb)):derives G(V.ranks(dst F T A)(s 0)D na nb(s 11)c d).
Proof.
 pose(sf:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ orig))). pose(mq:=and_left _ _ _ (H.ready b)). pose(mz:=and_left _ _ _ (and_right _ _ _ (H.ready b))). pose(Z:=dst F T A).
 assert(sv:derives G(ty Q(Succ(s 0))(s 1)(var name)(pi U B)))by(eapply ArithmeticFactTransport.transport;[|exact sf];eqs).
 pose(lk:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ mq hit sv)).
 pose(source:=ArithmeticFusedPathDeclarationSelectedSort.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b lk).
 pose(formed:=physical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b subject lit hit ft).
 pose(changeB:=ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mk second shape).
 assert(src_pi:derives G(ty Z(Succ(s 0))(s 1)(pi U(srt g0))(srt(r 7))))by(eapply ArithmeticFactTransport.transport;[|exact source];repeat first[split|exact tt|apply eq_reflexivity|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact shape]]).
 assert(dst_pi:derives G(ty Z(s 0)D(pi na(srt g0))(srt(r 7))))by(eapply ArithmeticFactTransport.transport;[|exact formed];repeat first[split|exact tt|apply eq_reflexivity|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|apply symmetry;exact changeB]]).
 pose(tyU:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ orig)))).
 eapply(S.codomain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g0 b mk size orig first second shape).
 eapply(ArithmeticFusedPathDeclarationProductSuccessor.transfer G Z(Succ(s 0))(s 1)U g0(s 0)D na g0(r 7)c cv mz src_pi dst_pi);
 [eapply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ (H.inside b));exact tyU|eapply(ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ (H.inside b));field orig].
Qed.
Theorem application G Q F T A v r p q root s D C K T1 A1 j f a U B c cv d dv x hc ha fl ar w name arg g0
 (b:H.basis G Q F T A(ArithmeticFusedPathDeclarationAllocation.wide v)v r p q root s D C)(sm:derives G(cfg Q K T1 A1 v r))(n:derives G(Eq(r 0)(root 0)))(u:derives G(Eq(r 2)(root 3)))
 (fund:derives G(pay Q(dst F T A)))(fq:derives G(frame q))(bounds:derives G(V.observer q v))
 (orig:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)U B c cv d dv x hc ha))(rawf:derives G(raw Q(s 2)(s 3)f fl))(rawa:derives G(raw Q(s 2)(s 3)a ar))
 (seen:derives G(ret Q(s 0)fl ar(s 7)(s 8)w))(var_f:derives G(Eq f(var name)))(var_a:derives G(Eq a(var arg)))(end0:derives G(Eq(s 5)(srt g0)))
 (captured:derives G(num Q name(s 2))):derives G(ty(dst F T A)(s 0)D(s 8)(srt g0)).
Proof.
 pose(scoped:=V.origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ b n u). pose(mq:=and_left _ _ _ (H.ready b)).
 pose(body:=ArithmeticFusedPathDeclarationSortedNeutral.rigid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq var_a end0 orig).
 pose(phys:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (H.physical b))))))).
 pose(out:=symmetry _ _ _ (ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mq phys end0)).
 assert(whole:derives G(op Q(s 0)(s 2)(s 3)f fl(unary CVar(w 0))(w 3)))by(exact(and_intro _ _ _ rawf(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ seen))))).
 eapply ArithmeticFactTransport.transport;[|eapply(H.head G Q F T A(ArithmeticFusedPathDeclarationAllocation.wide v)v r p q root s D C K T1 A1 f name U B fl(unary CVar(w 0))(w 3)(ty(dst F T A)(s 0)D(s 8)(s 11)) b sm n u
 (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ orig)))whole var_f)];[eqs|].
 intros J g M ur dr br da db na nb m mk size fun_ty shift dom cod;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose(step:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
 pose proof(m _ whole)as subj;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename in subj.
 pose proof(m _ orig)as slope;rewrite ArithmeticFusedPathDeclarationApplicationSource.fields_ren in slope.
 pose proof(m _ var_f)as lit;cbn[rename_formula]in lit;rewrite ArithmeticArgumentPruning.unary_rename in lit.
 pose proof(m _ body)as body1;cbn[rename_formula]in body1;rewrite ArithmeticArgumentPruning.unary_rename in body1.
 pose(group0:=ranks J(rename_parameters g Q)(O.rename_parameters g F)(rn g T)(rn g A)(rn g(ArithmeticFusedPathDeclarationAllocation.wide v))(rn g v)(ren g r)(ren g p)(ren g q)(ren g root)(ren g s)(rn g D)(rn g C)M
 (rn g j)(rn g f)(rn g a)(rn g U)(rn g B)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g hc)(rn g ha)(rn g fl)(unary CVar(rn g(w 0)))(rn g(w 3))(rn g name)(rn g g0)ur dr da na br db nb step slope subj lit ltac:(unfold num in captured;take m captured fact_rename)body1 mk size fun_ty dom cod).
 eapply(V.actual J(rename_parameters g Q)(O.rename_parameters g F)(rn g T)(rn g A)(rn g(ArithmeticFusedPathDeclarationAllocation.wide v))(rn g v)(ren g r)(ren g p)(ren g q)(ren g root)(ren g s)(rn g D)(rn g C)
 (rn g j)(rn g f)(rn g a)(rn g U)(rn g B)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g hc)(rn g ha)(rn g fl)(rn g ar)(ren g w)(rn g arg)M ur dr br da db na nb step);
 [take m fund ArithmeticFusedSymbolicLambdaReturn.price_ren|take m fq ArithmeticParallelPassObservation.frame_rename|take m bounds V.observer_ren|exact(m _ (fst scoped))|
 exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m(snd scoped))|exact slope|take m rawa fact_rename|take m seen ArithmeticFusedPathDeclarationNeutral.obs_ren|
 pose proof(m _ var_a)as lita;cbn[rename_formula]in lita;rewrite ArithmeticArgumentPruning.unary_rename in lita;exact lita|exact mk|exact size|exact fun_ty|exact shift|exact dom|exact cod|exact group0].
Qed.
End ArithmeticFusedPathDeclarationSelectedOperator.
Print Assumptions ArithmeticFusedPathDeclarationSelectedOperator.ranks.
Print Assumptions ArithmeticFusedPathDeclarationSelectedOperator.application.
