(** Recover a retained normal declaration in the designated checker at a
    cost measured solely in the original source bound. The auxiliary
    normality witness may have been computed in an arbitrarily large table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalizedModelExistence ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBinderRows ArithmeticProjectedRawInput ArithmeticDevelopedDeclarationGap
 ArithmeticFusedZeroBinderPrice ArithmeticFusedDomainQuotation ArithmeticSourceTypedEndpoint ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticModelCarrier
 ArithmeticSubstitutionModelRecovery ArithmeticRawNormalRecovery ArithmeticCapturedBetaEndpoint ArithmeticNormalQuotation ArithmeticQuoteOutputSyntax ArithmeticTypedSourcePackets.
Module ArithmeticDevelopedGapPrice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation it:=iterate. Local Abbreviation small:=ArithmeticFusedDomainQuotation.small.
Local Abbreviation capacity:=ArithmeticFusedDomainQuotation.capacity. Local Abbreviation amt v:=(it 153 v).
Local Ltac lift m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;exact v.
Definition priced G K v (sy:derives G(Le(it 306 v)(syntax_bound K)))(nr:derives G(Le(it 306 v)(normal_bound K))):
 derives G(And(Le(ArithmeticSubstitutionModelRecovery.syntax_limit(amt v))(syntax_bound K))(Le(capacity(amt v))(normal_bound K))).
Proof.
 apply and_intro;[eapply transitive;[exact(ArithmeticProjectedRawInput.low_cost G(amt v))|rewrite <-iterate_add;exact sy]|].
 eapply transitive;[apply(ArithmeticFusedZeroBinderPrice.one _ 107 ArithmeticSourceTypedEndpoint.quote_sub ArithmeticSourceTypedEndpoint.quote_height);apply reflexive|].
 rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 306);lia|exact nr].
Qed.
Definition output G K n k u X V Z:=forall J f d,mv G J f->
 derives J(row(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f X)(rn f V)d(rn f V))->derives J(rename_formula f Z).
Definition fixed G K P v n k u X V Z (mk:derives G(conditions K))(mp:derives G(conditions P))(norm:derives G(nf P n V))
 (bs:derives G(Le(it 306 v)(syntax_bound K)))(ba:derives G(Le(it 306 v)(normal_bound K)))(bn:derives G(Le n v))
 (raw:ArithmeticProjectedRawInput.value G v n k u X V)(go:output G K n k u X V Z):derives G Z.
Proof.
 destruct raw as [R mr old sc bv]. pose(D:=amt v). pose(paid:=priced G K v bs ba).
 assert(nn:derives G(Le n D)) by (eapply transitive;[exact bn|apply increasing]).
 assert(inside:derives G(Le D(syntax_bound K))) by (eapply transitive;[apply(height_monotone 153 306);lia|exact bs]).
 pose(op:=ArithmeticModelCarrier.original_fact G D(syntax_bound K)R(syntax_table K)Substitute[k;u;X;V]inside mr (original_model _ _ mk)old).
 pose(scope:=ArithmeticProjectedRawInput.small G(syntax_bound K)(syntax_table K)n V D(original_model _ _ mk)sc(successor_right _ _ _ nn)(successor_right _ _ _ bv)(and_left _ _ _ paid)).
 eapply ex_elim;[exact(ArithmeticNormalizedModelExistence.exists_model G(small D)(syntax_table K)(Succ(syntax_bound K))(Succ(small D)))|].
 match goal with |-derives (?F::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose proof(and_right _ _ _ (here C F))as aux end.
 pose(K1:=rename_parameters S K). pose(P1:=rename_parameters S P). pose(D1:=rn S D).
 unfold shift_term in aux;rewrite ArithmeticFusedDomainQuotation.small_rename in aux.
 pose proof(m _ mk)as mk1;rewrite conditions_rename in mk1. pose proof(m _ mp)as mp1;rewrite conditions_rename in mp1.
 pose proof(m _ scope)as scope1;rewrite fact_rename in scope1.
 match goal with |-derives ?J _=>assert(s:derives J (ArithmeticNormalizedFacts.fact(Var 0)(Succ(small D1))ArithmeticNormalizedProgram.Normal[rn S n;rn S V])) end.
 { eapply(ArithmeticRawNormalRecovery.recover _ true (normal_bound P1)(syntax_table P1)(Succ(syntax_bound P1))(normal_table P1)(syntax_bound K1)(syntax_table K1)(small D1)(Var 0)
 (invoke Scope[D1;D1])(rn S n)(rn S V));[exact(normal_model _ _ mp1)|exact(original_model _ _ mk1)|exact aux|apply reflexive|lift m norm ArithmeticHereditaryNormalSyntax.normal_rename|exact scope1|].
 exact(ArithmeticScopeCarrier.field_limit _ D1(rn S n)(rn S V)(m _ nn)(m _ bv)). }
 pose proof(m _ (and_right _ _ _ paid))as cost;cbn [rename_formula] in cost;rewrite ArithmeticFusedDomainQuotation.capacity_rename in cost.
 pose(cert:=ArithmeticNormalQuotation.quote_normal _ true(small D1)(syntax_table K1)(Succ(syntax_bound K1))(Var 0)(normal_bound K1)(normal_table K1)(rn S n)(rn S V)
 aux(normal_model _ _ mk1)cost s).
 eapply ex_elim;[exact cert|]. match goal with |-derives (?F::map shift_formula ?C) _=>pose(m1:=ArithmeticSourceModelWitnesses.under_binder C F);pose proof(and_right _ _ _ (and_right _ _ _ (here(map shift_formula C)F)))as rd end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(merge:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m m1).
 eapply(go _ _ (Var 0)merge);apply and_intro;[lift merge op fact_rename|].
 rewrite <-(ArithmeticCapturedBetaEndpoint.model_comp K S S),<-(rename_term_comp n S S),<-(rename_term_comp V S S);exact rd.
Qed.
End ArithmeticDevelopedGapPrice.
Print Assumptions ArithmeticDevelopedGapPrice.fixed.
