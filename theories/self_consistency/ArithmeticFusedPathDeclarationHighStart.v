(** The source lambda hypothesis at a high gate supplies a lambda and
    the exact two prices at every physically retained binder. A hidden
    classifier is initialized on the actual marked copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarations ArithmeticTypingShiftSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOperations ArithmeticTypingOffsetOrigin
 ArithmeticOffsetShiftNodeView ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticFusedPathDeclarationSignedStart ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationLambdaSeed ArithmeticFusedPathDeclarationSelectedProduct
 ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticSourceModelWitnesses ArithmeticDevelopedClassifierNormal
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicSiteGraph ArithmeticDevelopedRetainedGrades ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticParallelPassObservation
 ArithmeticDiscreteOrder ArithmeticNormalizedProgram ArithmeticSourceBinderOffsets ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticProjectedBinderOffsets ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticTermTowerBounds ArithmeticDevelopedCapturedLive ArithmeticFusedPathDeclarationSquarePrice.
Module ArithmeticFusedPathDeclarationHighStart.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module L:=ArithmeticFusedPathDeclarationSignedStart.ArithmeticFusedPathDeclarationSignedStart.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation lam:=(binary TLam). Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi).
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frame S X:=(ArithmeticSelectedDeclarationHead.inputs S(prefixes X)(obs X)). Local Abbreviation budget:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation pass:=ArithmeticParallelPassObservation.frame. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Definition retained G Q F T A price r n k C D u V U body Z (setup:derives G(cfg Q F T A price r))(point:derives G(pt Q F r n k C D u V))(origin:derives G(Eq(r 2)(lam U body)))
 (go:forall J f a t,mv G J f->derives J(Eq(rn f u)(lam a t))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ setup)))).
 assert(row:derives G(off F Zero k(lam U body)u))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ point)))];eqs).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticOffsetShiftNodeView.node_view G ArithmeticBinaryConstructors.LamNode _ _ _ _ Zero k U body u(ArithmeticTypingOffsetOperations.offset_model _ _ mf)row)].
 unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>2+i)(Var 1)(Var 0)(ArithmeticSourceModelWitnesses.under_block 2 G(O.offset_bound F)_));eapply and_left;apply here.
Qed.
Definition at_point G Q F T A v r p q root s D C V t U c d w control y srcA body S P R W B Z (X:=Settings(dst F T A)P R W B)
 (base:H.basis G Q F T A(wide v)v r p q root s D C)(rn0:derives G(Eq(r 0)(root 0)))(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V))
 (orig:derives G(Eq(r 2)(lam srcA body)))(mx:derives G(ready X))(fr:derives G(frame S X))(size:derives G(budget Q w))
 (classified:derives G(typed Q(Succ(s 0))(s 1)t U))(formed:derives G(typed(obs X)(Succ(s 0))(s 1)U(srt c)))
 (credit:derives G(Le(r 8)d))(recorded:derives G(pass control))(scope:sc G(s 0)(s 3))(raw:val G w(s 0)(s 2)(s 3)U y)
 (go:forall J f A0 body0 (m:mv G J f)(r0:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m raw),
 derives J(Eq(rn f(s 3))(lam A0 body0))->
 (forall K z B0,mv J K z->derives K(Eq(rn z(rn f V))(pi(rn z A0)B0))->derives K(ArithmeticFusedPathDeclarationProductReceipt.receipt(obs(ren z(ren f X)))(rn z(rn f(s 0)))(rn z(rn f(s 2)))(rn z(rn f(s 1)))(rn z(rn f D))(rn z A0)B0(rn z(rn f(r 7)))))->
 L.sources J(ren f X)(rn f w)(rn f(s 0))(rn f(s 2))(rn f(s 1))(rn f D)(rn f U)(rn f c)(rn f(s 3))(rn f V)(rn f(r 8))(rn f d)(act f control)(rn f y)A0 r0(rename_formula f Z)):
 derives G Z.
Proof.
 pose(mq:=and_left _ _ _ (H.ready base)). pose(mz:=and_left _ _ _ (and_right _ _ _ (H.ready base))).
 pose(normal:=ArithmeticDevelopedClassifierNormal.fixed G Q(dst F T A)v(Succ(s 0))(s 1)t U mq mz(H.small base)(H.funds base)classified).
 pose(cap:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)[Succ(s 0);s 1;t;U]3 classified))(and_right _ _ _ size)).
 pose(seed:=ArithmeticDevelopedCapturedLive.seed_at G Q F T A(wide v)v r p q root s D C V U c d w control S P R W B base rn0 mx fr point normal formed size cap credit recorded).
 pose(actual:=ArithmeticFusedPathDeclarationLambdaSeed.actual_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base point).
 eapply(retained _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (H.ready base)point orig);intros J f A0 body0 m shape.
 pose(r0:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m raw). pose(source:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scope).
 destruct seed as [M F0 N TY track _ _ _ cut _ _ _ _ _].
 eapply(L.at_value J(ren f X)(ArithmeticTypingShiftSetup.rename_parameters f S)(rn f(s 0))(rn f(s 2))(rn f(s 1))(rn f D)(rn f U)(rn f c)(rn f(s 3))(rn f V)(rn f(r 7))(rn f(r 8))(rn f d)(rn f w)(act f control)(rn f y)A0 body0(rename_formula f Z));
 first[exact shape|exact r0|exact source|exact(m _ cut)|exact(m _ credit)|take m M ArithmeticSelectedStampLeaves.ready_ren|take m F0 ArithmeticSelectedDeclarationHead.inputs_ren|
 take m N ArithmeticHereditaryNormalSyntax.normal_rename|take m track ArithmeticSelectedDeclarations.tracks_ren|take m actual ArithmeticSourceBinderOffsets.input_ren|take m recorded ArithmeticParallelPassObservation.frame_rename|
 pose proof(m _ TY)as tt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in tt;exact tt|idtac].
 apply(go J f A0 body0 m shape). intros K z B0 later product.
 pose(joined:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m later). pose(fg:=fun i=>z(f i)).
 pose(b:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ joined base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in b.
 pose proof(joined _ point)as hit;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in hit. rewrite rename_term_comp in product.
 rewrite ren_comp;repeat rewrite rename_term_comp. exact(ArithmeticFusedPathDeclarationSelectedProduct.physical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b hit product).
Qed.
End ArithmeticFusedPathDeclarationHighStart.
Print Assumptions ArithmeticFusedPathDeclarationHighStart.at_point.
