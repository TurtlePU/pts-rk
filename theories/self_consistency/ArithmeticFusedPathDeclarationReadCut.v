(** Substitute at an arbitrary retained-binder cutoff in a counted
    original ReadN derivation. Identity on the fixed replacement costs
    zero, so the lifted path uses at most the source ReadN script. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedSourcePackets ArithmeticHereditaryNormalSetup ArithmeticProjectedRawInput
 ArithmeticReadbackCommonChain ArithmeticUniformSubstitutionReadback ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticStandardIdentity ArithmeticStandardBounds
 ArithmeticConstructedSubstitution ArithmeticConstructedSubstitutionInput ArithmeticConstructedSubstitutionSyntax ArithmeticCountedModelBounds
 ArithmeticFusedSymbolicReadSubstitution ArithmeticFusedSymbolicReadPath ArithmeticFusedZeroSelection ArithmeticModelCarrier ArithmeticSubstitutionCrossModel
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFactTransport.
Module ArithmeticFusedPathDeclarationReadCut.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation std:=ArithmeticStandardProgram.fact. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation cm:=ArithmeticStandardChainSyntax.common. Local Abbreviation path:=ArithmeticStandardChainSyntax.chain.
Local Abbreviation res:=ArithmeticReadbackCommonChain.result. Local Abbreviation pkg:=ArithmeticConstructedSubstitutionSyntax.package. Local Abbreviation pt:=ArithmeticConstructedSubstitutionSyntax.point.
Local Abbreviation sub W R k u x y:=(fact R(Succ W)Substitute[k;u;x;y]). Local Abbreviation orig W R:=(model W R(Succ W)).
Local Abbreviation rooms:=ArithmeticFusedSymbolicReadSubstitution.rooms.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition counted G W R N H S n k u t h T X (m:derives G(cm W R N H S))(d:derives G(Le k n))(rd:derives G(res W R N S(Succ n)t h T))
 (su:derives G(fact R(Succ W)Scope[n;u]))(id0:derives G(std W S n u Zero u))
 (go:forall J g i,mv G J g->derives J(Le i(rn g h))->derives J(pkg(rn g W)(rn g n)(rn g k)(rn g u)(rn g u)Zero(rn g t)i(rn g T))->derives J(rename_formula g X)):derives G X.
Proof.
 eapply ex_elim;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))|].
 match goal with |-derives (?V::?K) _=>pose(move:=ArithmeticSourceModelWitnesses.under_binder G V);pose(r:=here K V)end.
 pose proof(move _ m)as mm;rewrite ArithmeticStandardChainSyntax.common_rename in mm.
 pose proof(move _ rd)as rr;rewrite ArithmeticReadbackCommonChain.result_rename in rr.
 pose proof(move _ su)as ss;rewrite fact_rename in ss. pose proof(move _ id0)as ii;rewrite ArithmeticStandardProgram.fact_rename in ii.
 eapply(go _ Datatypes.S(Var 0)move);[exact(and_left _ _ _ r)|].
 eapply ArithmeticConstructedSubstitution.transport,ArithmeticConstructedSubstitutionInput.introduce;[exact (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ mm)|
 exact (ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ mm)|exact (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ mm)|
 exact (ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ mm)|exact(move _ d)|exact ss|exact ss|exact ii|exact(and_left _ _ _ (and_right _ _ _ rr))|exact(and_right _ _ _ r)].
Qed.
Definition at_read G Q n k u t h T X (model0:derives G(conditions Q))(d:derives G(Le k n))(rd:derives G(read Q(Succ n)t h T))(scope:sc G n u)
 (go:forall J g W i,mv G J g->derives J(Le i(rn g h))->derives J(pkg W(rn g n)(rn g k)(rn g u)(rn g u)Zero(rn g t)i(rn g T))->derives J(rename_formula g X)):derives G X.
Proof.
 destruct scope as [I [L [mI sr]]]. pose(W:=rooms Q I). eapply (ArithmeticFusedSymbolicReadSubstitution.fresh G W X);intros J f R N H S move models.
 pose proof(move _ model0)as mm;rewrite conditions_rename in mm. pose proof(move _ rd)as rr;rewrite ArithmeticTypedSourcePackets.read_rename in rr.
 pose proof(move _ mI)as m0;rewrite model_rename in m0. pose proof(move _ sr)as ss;rewrite fact_rename in ss.
 assert(pay:derives J(Le (ArithmeticReadbackCommonChain.limit (rn f(syntax_bound Q))(rn f(normal_bound Q)))(rn f W))).
 {rewrite <-ArithmeticUniformSubstitutionReadback.readback_limit_rename;apply (move (Le _ W));unfold W,rooms;ArithmeticFusedZeroSelection.pick. }
 assert(size:derives J(Le(ArithmeticStandardBounds.limit(rn f I))(rn f W)))by
 (rewrite <-ArithmeticStandardBounds.limit_rename;apply(move (Le _ W));unfold W,rooms;ArithmeticFusedZeroSelection.pick).
 assert(rawsize:derives J(Le(rn f I)(rn f W)))by (apply(move (Le I W));unfold W,rooms;ArithmeticFusedZeroSelection.pick).
 pose(sc0:=ArithmeticModelCarrier.original_fact J(rn f I)(rn f W)(rn f L)R Scope[rn f n;rn f u]rawsize m0 (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ models)ss).
 pose(id0:=ArithmeticStandardIdentity.identity J(rn f I)(rn f L)(rn f W)N(Succ(rn f W))H(rn f W)S(rn f n)(rn f u)m0
 (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ models)(ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ models)size size ss).
 pose(input:=and_intro _ _ _ (original_model _ _ mm)(and_intro _ _ _ (normal_model _ _ mm)rr)).
 pose(path0:=ArithmeticReadbackCommonChain.export J _ _ _ _ (rn f W) R N H S(Succ(rn f n))(rn f t)(rn f h)(rn f T)input models(ArithmeticUniformSubstitutionReadback.readback_capacity _ _ _ _ pay)).
 eapply (counted J(rn f W)R N H S(rn f n)(rn f k)(rn f u)(rn f t)(rn f h)(rn f T)_ models(move _ d)path0 sc0 id0);intros K l i m cost pack.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in cost;repeat rewrite rename_term_comp in pack.
 exact(go K(fun j=>l(f j))_ i(join _ _ _ _ _ move m)cost pack).
Qed.
Definition output G n x h y X:=forall J f A B C D R N H S i,mv G J f->derives J(path A B C D R N H S)->
 derives J(Le i(rn f h))->derives J(std D S(rn f n)(rn f x)i(rn f y))->derives J(rename_formula f X).
Definition carry G n x h y X J f (m:mv G J f)(go:output G n x h y X):output J(rn f n)(rn f x)(rn f h)(rn f y)(rename_formula f X).
Proof. intros K l A B C D R N H S i more models bound path0;rewrite ArithmeticDomainSyntax.rename_formula_comp;
 repeat rewrite rename_term_comp in bound;repeat rewrite rename_term_comp in path0;exact(go K _ A B C D R N H S i(join _ _ _ _ _ m more)models bound path0). Qed.
Definition from_point G W n k u t T i D V R N H S a b mass h I M I1 M1 x y X (limit:derives G(Le i h))(models:derives G(pt W n k u u Zero t i T D V R N H S a b mass))
 (mx:derives G(orig I M))(sx:derives G(sub I M k u t x))(my:derives G(orig I1 M1))(sy:derives G(sub I1 M1 k u T y))(go:output G n x h y X):derives G X.
Proof.
 pose(W0:=ArithmeticCountedModelBounds.sub W).
 assert(mt:derives G(orig W0 D))by field models. assert(sa:derives G(sub W0 D k u t a))by field models. assert(sb:derives G(sub W0 D k u T b))by field models.
 pose(ea:=ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ _ _ _ _ _ mt mx sa sx).
 pose(eb:=ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ _ _ _ _ _ mt my sb sy).
 assert(ch:derives G(path (ArithmeticCountedModelBounds.common W)(ArithmeticCountedModelBounds.normal W)(ArithmeticCountedModelBounds.path W)(ArithmeticCountedModelBounds.standard W)R N H S))
 by (unfold path;repeat first [solve[field models]|apply and_intro]).
 eapply (ArithmeticFusedSymbolicReadPath.open_count G W S n a b i mass X);[field models|];intros J f count move bound run.
 pose proof(move _ ch)as cc;rewrite ArithmeticStandardChainSyntax.chain_rename in cc.
 eapply (go J f _ _ _ _ _ _ _ _ count move cc(transitive _ _ _ _ bound(move _ limit)));eapply ArithmeticFactTransport.transport;[|exact run];repeat first [split|exact tt|apply eq_reflexivity|exact(move _ ea)|exact(move _ eb)].
Qed.
Definition from_package G W n k u t T i h I R I1 R1 x y X (limit:derives G(Le i h))(pack:derives G(pkg W n k u u Zero t i T))
 (mx:derives G(orig I R))(sx:derives G(sub I R k u t x))(my:derives G(orig I1 R1))(sy:derives G(sub I1 R1 k u T y))(go:output G n x h y X):derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact pack];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?V::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 9 G(ArithmeticConstructedSubstitutionSyntax.storage W)V);pose(info:=here K V)end.
 pose proof(m _ mx)as mm;rewrite model_rename in mm. pose proof(m _ my)as mm1;rewrite model_rename in mm1.
 pose proof(m _ sx)as ss;rewrite fact_rename in ss. pose proof(m _ sy)as ss1;rewrite fact_rename in ss1.
 eapply from_point;[exact(m _ limit)|exact info|exact mm|exact ss|exact mm1|exact ss1|exact(carry _ _ _ _ _ _ _ _ m go)].
Qed.
Theorem named G Q n k u t h T I R I1 R1 x y X (model0:derives G(conditions Q))(d:derives G(Le k n))(rd:derives G(read Q(Succ n)t h T))(scope:sc G n u)
 (mx:derives G(orig I R))(sx:derives G(sub I R k u t x))(my:derives G(orig I1 R1))(sy:derives G(sub I1 R1 k u T y))(go:output G n x h y X):derives G X.
Proof.
 eapply (at_read G Q n k u t h T X model0 d rd scope);intros J f W i m price pack.
 pose proof(m _ mx)as mm;rewrite model_rename in mm. pose proof(m _ my)as mm1;rewrite model_rename in mm1.
 pose proof(m _ sx)as ss;rewrite fact_rename in ss. pose proof(m _ sy)as ss1;rewrite fact_rename in ss1.
 eapply from_package;[exact price|exact pack|exact mm|exact ss|exact mm1|exact ss1|exact(carry _ _ _ _ _ _ _ _ m go)].
Qed.
End ArithmeticFusedPathDeclarationReadCut.
Print Assumptions ArithmeticFusedPathDeclarationReadCut.named.
