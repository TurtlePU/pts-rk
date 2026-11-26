(** Removing the last slot in a block of shifts actually computes the
    retained declaration. The resulting read is constructed from its
    normality, without an input script for the hidden classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticFactTransport ArithmeticModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticTypedModelSyntax ArithmeticTypedSourceTransfer ArithmeticFusedZeroSelection ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticQuoteOutputSyntax ArithmeticTypedSourcePackets
 ArithmeticFusedPathDeclarationGap ArithmeticProjectedRawInput ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticFusedSymbolicVariableDepth ArithmeticCapturedBinderRows.
Module ArithmeticDevelopedDeclarationGap.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation raw W R k u T V:=(fact R(Succ W)Substitute[k;u;T;V]). Local Abbreviation model0 W R:=(model W R(Succ W)).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Ltac lift m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;exact v.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition output G n k u T V Z:=forall J f K d,mv G J f->derives J(conditions K)->
 derives J(row K(rn f n)(rn f k)(rn f u)(rn f T)(rn f V)d(rn f V))->derives J(rename_formula f Z).
Definition quote G P W R n k u T V Z (mp:derives G(conditions P))(nv:derives G(nf P n V))(mr:derives G(model0 W R))
 (value:derives G(raw W R k u T V))(go:output G n k u T V Z):derives G Z.
Proof.
 pose(B:=sum[n;V]). pose(X:=sum[syntax_bound P;normal_bound P;W;ArithmeticPolynomialWorkerScope.capacity B;ArithmeticFusedDomainQuotation.capacity B]).
 eapply(ArithmeticSourceModelWitnesses.with_model G X);intros J f A H E I m _ _ _ _ mk.
 pose(K:=ArithmeticTypedModelSyntax.instance(rn f X)A H E I).
 assert(syn:derives J(Le(rn f X)(syntax_bound K))) by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert(aux:derives J(Le(rn f X)(normal_bound K))) by apply ArithmeticTypedModelSyntax.normal_cover.
 assert(ip:derives J(ArithmeticTypedSourceTransfer.includes(rename_parameters f P)K)).
 { apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;lift m mp conditions_rename|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mk|apply and_intro]];
 eapply transitive;[apply(m(Le(syntax_bound P)X))|exact syn|apply(m(Le(normal_bound P)X))|exact aux];unfold X;ArithmeticFusedZeroSelection.pick. }
 assert(op:derives J(raw(syntax_bound K)(syntax_table K)(rn f k)(rn f u)(rn f T)(rn f V))).
 { eapply(ArithmeticModelCarrier.original_fact J(rn f W)(syntax_bound K)(rn f R)(syntax_table K)Substitute);
 [eapply transitive;[apply(m(Le W X));unfold X;ArithmeticFusedZeroSelection.pick|exact syn]|lift m mr model_rename|exact(original_model _ _ mk)|lift m value fact_rename]. }
 assert(cert:derives J(ArithmeticQuoteOutputSyntax.certificate true(normal_bound K)(normal_table K)(rn f n)(rn f V))).
 { eapply(ArithmeticFusedDomainQuotation.quote J K(rn f B));[exact mk|rewrite <-ArithmeticPolynomialWorkerScope.capacity_rename|rewrite <-ArithmeticFusedDomainQuotation.capacity_rename|apply(m(Le n B))|apply(m(Le V B))|];
 [eapply transitive;[apply(m(Le _ X));unfold X;ArithmeticFusedZeroSelection.pick|exact syn]
 |eapply transitive;[apply(m(Le _ X));unfold X;ArithmeticFusedZeroSelection.pick|exact aux]
 |unfold B;ArithmeticFusedZeroSelection.pick|unfold B;ArithmeticFusedZeroSelection.pick
 |eapply(ArithmeticTypedSourceTransfer.auxiliary J(rename_parameters f P)K ArithmeticNormalizedProgram.Normal [rn f n;rn f V]);[exact ip|lift m nv ArithmeticHereditaryNormalSyntax.normal_rename]]. }
 eapply ex_elim;[exact cert|]. match goal with |-derives (?F::?C) _=>pose(next:=ArithmeticSourceModelWitnesses.under_binder J F);pose(read0:=and_right _ _ _ (and_right _ _ _ (here C F)))end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(go _ (fun z=>S(f z))(rename_parameters S K)(Var 0)(join _ _ _ _ _ m next));[lift next mk conditions_rename|].
 apply and_intro;[pose proof(next _ op) as t;rewrite fact_rename in t;cbn [map] in t;repeat rewrite rename_term_comp in t;exact t|
 rewrite <-(rename_term_comp n S f),<-(rename_term_comp V S f);exact read0].
Qed.
Definition observed G F B m n k u a T V Z (mf:derives G(ArithmeticTypingOffsetSetup.conditions F))
 (age:derives G(ArithmeticFusedSymbolicVariableDepth.depth m k n))(fit:derives G(Le(Succ k)(U.source_bound(O.substitutions F))))
 (su:sc G n u)(sa:derives G(ArithmeticTypingOffsetOrigin.type_scope F m a))(first:derives G(off F Zero k a V))(last:derives G(off F Zero(Succ k)a T))
 (bn:derives G(Le n B))(bu:derives G(Le u B))(bt:derives G(Le T B))
 (go:forall J f,mv G J f->ArithmeticProjectedRawInput.value J(rn f B)(rn f n)(rn f k)(rn f u)(rn f T)(rn f V)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(ms:=ArithmeticTypingOffsetModels.substitution_conditions _ _ mf).
 pose(sc0:=ArithmeticOffsetSubstitutionCarrier.offset_scope G(O.substitutions F)m Zero(Succ k)a T ms fit (zero _ _)sa last).
 pose(height:=ArithmeticFusedSymbolicVariableDepth.lift G m k n(Succ k)(Succ n)age (eq_reflexivity _ _)(eq_reflexivity _ _)).
 assert(st:sc G(Succ n)T).
 { exists(U.raw_source_bound(O.substitutions F)),(U.raw_source_table(O.substitutions F));split;[exact(U.raw_source_model _ _ ms)|].
 eapply ArithmeticFactTransport.transport;[|exact sc0];eqs. }
 eapply(ArithmeticProjectedRawInput.observe G B n k u T Z su st (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age)bn bu bt).
 intros J f x move v;destruct v as [R mr op scx bx].
 pose(E:=O.rename_parameters f F).
 pose(eq:=ArithmeticFusedPathDeclarationGap.cancel J E(rn f m)(rn f k)(rn f a)(rn f V)(rn f T)_ R (rn f u)x
 ltac:(lift move mf ArithmeticTypingOffsetSetup.conditions_rename) mr (move _ fit) ltac:(lift move sa ArithmeticTypingOffsetOrigin.type_scope_rename)
 ltac:(lift move first ArithmeticTypingOffsetOrigin.offset_rename)ltac:(lift move last ArithmeticTypingOffsetOrigin.offset_rename)op).
 assert(found:derives J(raw _ R(rn f k)(rn f u)(rn f T)(rn f V))) by (eapply ArithmeticFactTransport.transport;[|exact op];eqs).
 eapply(go J f move);refine(ArithmeticProjectedRawInput.Value _ _ _ _ _ _ _ R mr found _ _).
 - destruct scx as [W [S [ok sc0x]]];exists W,S;split;[exact ok|eapply ArithmeticFactTransport.transport;[|exact sc0x];eqs].
 - eapply left_equality;[exact eq|exact bx].
Qed.
Definition construct G P F m n k u a T V Z (mp:derives G(conditions P))(nf0:derives G(nf P n V))(mf:derives G(ArithmeticTypingOffsetSetup.conditions F))
 (age:derives G(ArithmeticFusedSymbolicVariableDepth.depth m k n))(fit:derives G(Le(Succ k)(U.source_bound(O.substitutions F))))
 (su:sc G n u)(sa:derives G(ArithmeticTypingOffsetOrigin.type_scope F m a))(first:derives G(off F Zero k a V))(last:derives G(off F Zero(Succ k)a T))
 (go:output G n k u T V Z):derives G Z.
Proof.
 pose(B:=sum[n;u;T]);eapply(observed G F B m n k u a T V Z mf age fit su sa first last);
 [unfold B;ArithmeticFusedZeroSelection.pick|unfold B;ArithmeticFusedZeroSelection.pick|unfold B;ArithmeticFusedZeroSelection.pick|].
 intros J f move v;destruct v as [R mr found _ _].
 eapply(quote J(rename_parameters f P)_ R(rn f n)(rn f k)(rn f u)(rn f T)(rn f V)_
 ltac:(lift move mp conditions_rename)ltac:(lift move nf0 ArithmeticHereditaryNormalSyntax.normal_rename)mr found).
 intros K g Y d more my rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rd.
 exact(go _ _ Y d(join _ _ _ _ _ move more)my rd).
Qed.
End ArithmeticDevelopedDeclarationGap.
Print Assumptions ArithmeticDevelopedDeclarationGap.construct.
