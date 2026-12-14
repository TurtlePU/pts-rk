(** Successful hidden classifier reads at all three kinds of declaration.
    The selected operand and every older variable use genuine canceling
    substitutions. Newer variables use the observation saved at the binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedSourceLeafPackets ArithmeticCapturedBinderRows ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticFactTransport
 ArithmeticTypedModelSyntax ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedZeroSelection ArithmeticNormalLookup ArithmeticFusedHigherSweepWorker
 ArithmeticDevelopedDeclarationGap ArithmeticDevelopedDeclarationLookup ArithmeticDevelopedDeclarationLift ArithmeticFusedPathDeclarationOperand ArithmeticFusedPathDeclarationSelected
 ArithmeticFusedPathDeclarationOlderMap ArithmeticFusedPathDeclarationOlder ArithmeticProjectedBinderWeakening ArithmeticFusedSymbolicVariableDepth ArithmeticCallBounds
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicSiteGraph
 ArithmeticProjectedRawInput ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticDiscreteOrder.
Module ArithmeticDevelopedDeclarationRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module M:=ArithmeticFusedPathDeclarationOlderMap.ArithmeticFusedPathDeclarationOlderMap.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation get Q E i V:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[E;i;V]). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation room:=ArithmeticFusedSymbolicDeclarationRead.room.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Ltac lift m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;exact v.
Local Ltac pay P:=eapply transitive with(t:=room P);[unfold room;ArithmeticFusedZeroSelection.pick|first[apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition output G n k u X Z:=forall J f K raw d V,mv G J f->derives J(conditions K)->
 derives J(row K(rn f n)(rn f k)(rn f u)(rn f X)raw d V)->derives J(rename_formula f Z).
Definition normal_lookup G Q n D i V Z (mq:derives G(conditions Q))(ctx:derives G(wf Q n D))(lk:derives G(get Q D i V))
 (go:forall J f P,mv G J f->derives J(conditions P)->derives J(nf P(rn f n)(rn f V))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(room Q));intros J f R N T E m _ _ _ _ mm.
 rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren in mm. pose(P:=rename_parameters f Q). pose(K:=ArithmeticTypedModelSyntax.instance(room P)R N T E).
 pose proof(m _ mq) as mr;rewrite conditions_rename in mr. pose proof(m _ ctx) as wf0;unfold wf in wf0;rewrite ArithmeticNormalizedFacts.fact_rename in wf0.
 eapply(go J f K m mm). eapply(ArithmeticNormalLookup.lookup_normal J(normal_bound P)(syntax_bound P)(syntax_bound K)(normal_bound K)(syntax_table P)(syntax_table K)(normal_table P)(normal_table K)(rn f n)(rn f D)(rn f i)(rn f V));
 [pay P|pay P|exact(original_model _ _ mr)|exact(original_model _ _ mm)|exact(normal_model _ _ mr)|exact(normal_model _ _ mm)|exact wf0|lift m lk fact_rename].
Qed.
(** A gap at a genuine declaration can be evaluated at any supplied bound
    on its three inputs. This uses the original shifts and scopes. *)
Definition evaluation G n k u X V:=forall B Z,derives G(Le n B)->derives G(Le u B)->derives G(Le X B)->
 (forall J f,mv G J f->ArithmeticProjectedRawInput.value J(rn f B)(rn f n)(rn f k)(rn f u)(rn f X)(rn f V)->derives J(rename_formula f Z))->derives G Z.
Definition diagonal G n k u X Z:=forall J f P V,mv G J f->derives J(conditions P)->derives J(nf P(rn f n)V)->
 evaluation J(rn f n)(rn f k)(rn f u)(rn f X)V->derives J(rename_formula f Z).
Definition quoted G n k u X Z (go:output G n k u X Z):diagonal G n k u X Z.
Proof.
 intros J f P V m mp nf0 compute;pose(B:=ArithmeticFusedZeroSelection.sum[rn f n;rn f u;rn f X]).
 eapply(compute B);[unfold B;ArithmeticFusedZeroSelection.pick|unfold B;ArithmeticFusedZeroSelection.pick|unfold B;ArithmeticFusedZeroSelection.pick|].
 intros K g more val;destruct val as [R mr raw _ _]. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(more _ nf0)as norm;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,rename_term_comp in norm.
 repeat rewrite rename_term_comp in raw. pose(merged:=join _ _ _ _ _ m more).
 eapply(ArithmeticDevelopedDeclarationGap.quote K(rename_parameters g P)_ R _ _ _ _ _ _ ltac:(lift more mp conditions_rename)norm mr raw).
 intros L h Y d next my row0;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in row0.
 exact(go L _ Y _ d _ (join _ _ _ _ _ merged next)my row0).
Qed.
Definition selected_origin G Q F T A budget r n k C D u V X Z (ready:derives G(cfg Q F T A budget r))(age:derives G(depth(r 0)k n))
 (entry:derives G(pt Q F r n k C D u V))(tracked:derives G(ArithmeticFusedPathDeclarationSelected.tracked Q F(r 3)k C))
 (lk:derives G(get Q C k X))(su:sc G n u)(go:forall P V,derives G(conditions P)->derives G(nf P n V)->evaluation G n k u X V->derives G Z):derives G Z.
Proof.
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(orig:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose(first:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ entry))).
 pose(last:=ArithmeticFusedPathDeclarationSelected.at_lookup _ _ _ _ _ _ _ tracked lk).
 pose(scope:=ArithmeticFusedPathDeclarationSelected.scope_root _ _ _ _ _ _ _ ready).
 pose(b:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[C;k;X]1 lk)).
 pose(fit:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ ready b)).
 pose(norm:=ArithmeticFusedPathDeclarationOperand.normal G F(r 0)k(r 3)V m (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ orig)))scope
 (ArithmeticCallBounds.forget_successor _ _ _ fit)first).
 assert(nv:derives G(nf(dst F T A)n V)) by (eapply ArithmeticFactTransport.transport;[|exact norm];eqs).
 eapply(go(dst F T A)V (and_left _ _ _ (and_right _ _ _ ready))nv).
 intros B Y bn bu bt use;exact(ArithmeticDevelopedDeclarationGap.observed G F B(r 0)n k u(r 3)X V Y m age fit su scope first last bn bu bt use).
Qed.
Definition older_origin G Q F T A budget r n k C D u i X Z (ready:derives G(cfg Q F T A budget r))(age:derives G(depth(r 0)k n))
 (formed:derives G(wf(dst F T A)n D))(tracked:derives G(M.tracked Q F(r 0)k C D))
 (above:derives G(Le k i))(lk:derives G(get Q C(Succ i)X))(su:sc G n u)(go:diagonal G n k u X Z):derives G Z.
Proof.
 pose(boxed:=M.at_lookup _ _ _ _ _ _ _ _ _ tracked above lk).
 pose(ib:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[C;Succ i;X]1 lk)).
 pose(kb:=transitive _ _ _ _ above (ArithmeticCallBounds.forget_successor _ _ _ ib)).
 pose(fit:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ ready kb)).
 eapply M.open0;[exact boxed|];intros J f a V move w.
 pose proof(move _ ready) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof(move _ formed) as fw;unfold wf in fw;rewrite ArithmeticNormalizedFacts.fact_rename in fw.
 pose(P:=dst (O.rename_parameters f F)(rn f T)(rn f A)).
 eapply(normal_lookup J P(rn f n)(rn f D)(rn f i)V _ (and_left _ _ _ (and_right _ _ _ rr))fw (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ w)))).
 intros K g Y more my nf0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(merge:=join _ _ _ _ _ move more).
 pose proof(merge _ ready) as rk;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rk.
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rk)))).
 pose proof(more _ (and_left _ _ _ w))as sr;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in sr.
 pose proof(more _ (and_left _ _ _ (and_right _ _ _ w)))as o1;rewrite ArithmeticTypingOffsetOrigin.offset_rename in o1.
 pose proof(more _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ w))))as o2;rewrite ArithmeticTypingOffsetOrigin.offset_rename in o2.
 rewrite ArithmeticDevelopedDeclarationLift.composed,!rename_term_comp in sr,o1,o2. cbn [rename_term] in o2;rewrite rename_term_comp in o2;rewrite rename_term_comp in nf0.
 eapply(go K _ Y(rn g V)merge my nf0).
 intros B Y0 bn bu bt use;exact(ArithmeticDevelopedDeclarationGap.observed K _ B _ _ _ _ _ _ _ Y0 m (merge _ age)(merge _ fit)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ merge su)sr o1 o2 bn bu bt use).
Qed.
Definition selected G Q F T A budget r n k C D u V X Z (ready:derives G(cfg Q F T A budget r))(age:derives G(depth(r 0)k n))
 (entry:derives G(pt Q F r n k C D u V))(tracked:derives G(ArithmeticFusedPathDeclarationSelected.tracked Q F(r 3)k C))
 (lk:derives G(get Q C k X))(su:sc G n u)(go:output G n k u X Z):derives G Z.
Proof.
 eapply(selected_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready age entry tracked lk su).
 intros P Y mp ny compute;pose(B:=ArithmeticFusedZeroSelection.sum[n;u;X]).
 eapply(compute B);[unfold B;ArithmeticFusedZeroSelection.pick|unfold B;ArithmeticFusedZeroSelection.pick|unfold B;ArithmeticFusedZeroSelection.pick|].
 intros J f m val;destruct val as [R mr raw _ _].
 eapply(ArithmeticDevelopedDeclarationGap.quote J(rename_parameters f P)_ R _ _ _ _ _ _ ltac:(lift m mp conditions_rename)ltac:(lift m ny ArithmeticHereditaryNormalSyntax.normal_rename)mr raw).
 intros K g Y0 d next mc rr;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rr;exact(go K _ Y0 _ d _(join _ _ _ _ _ m next)mc rr).
Qed.
Definition older G Q F T A budget r n k C D u i X Z (ready:derives G(cfg Q F T A budget r))(age:derives G(depth(r 0)k n))
 (formed:derives G(wf(dst F T A)n D))(tracked:derives G(M.tracked Q F(r 0)k C D))
 (above:derives G(Le k i))(lk:derives G(get Q C(Succ i)X))(su:sc G n u)(go:output G n k u X Z):derives G Z.
Proof. exact(older_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready age formed tracked above lk su(quoted _ _ _ _ _ _ go)). Qed.
End ArithmeticDevelopedDeclarationRead.
Print Assumptions ArithmeticDevelopedDeclarationRead.selected.
Print Assumptions ArithmeticDevelopedDeclarationRead.older.
