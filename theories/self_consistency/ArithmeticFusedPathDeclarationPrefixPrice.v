(** Price the counted substitution prefix at data-sized dimensions. One
    142-level tower covers the source ReadN and a zero-step identity on
    the replacement. A 640-level common Standard checker then carries
    both named substituted endpoints, at every cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticProjectedRawInput ArithmeticTermTowerBounds
 ArithmeticReadbackCommonChain ArithmeticReadbackScopeBounds ArithmeticStandardIdentity ArithmeticStandardBounds ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticStandardChainTransport
 ArithmeticConstructedSubstitutionSyntax ArithmeticCountedModelBounds ArithmeticCountedSquareHeight ArithmeticFusedPathDeclarationReadCut ArithmeticFusedSymbolicReadPath ArithmeticFusedSymbolicReadSubstitution
 ArithmeticUniformSubstitutionReadback ArithmeticSubstitutionSquareCapacity ArithmeticSubstitutionReadbackSquare ArithmeticSubstitutionModelRecovery ArithmeticSubstitutionCrossModel
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticFusedZeroBinderPrice ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticModelCarrier
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticDomainSyntax ArithmeticFactTransport ArithmeticSeededGreedyReadback ArithmeticDevelopedClassifierPrefix.
Module ArithmeticFusedPathDeclarationPrefixPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module C:=ArithmeticCountedModelBounds.ArithmeticCountedModelBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation scoped:=ArithmeticProjectedRawInput.scoped. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation mod0 W R:=(model W R(Succ W)). Local Abbreviation scope W R n t:=(fact R(Succ W)Scope[n;t]).
Local Abbreviation sub W R k u t x:=(fact R(Succ W)Substitute[k;u;t;x]). Local Abbreviation low:=ArithmeticSubstitutionModelRecovery.syntax_limit.
Local Abbreviation common:=ArithmeticStandardChainSyntax.common. Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain. Local Abbreviation path:=ArithmeticStandardProgram.ArithmeticStandardProgram.fact.
Local Abbreviation pkg:=ArithmeticConstructedSubstitutionSyntax.package. Local Abbreviation pt:=ArithmeticConstructedSubstitutionSyntax.point.
Local Abbreviation small:=(iterate 142). Local Abbreviation large:=(iterate 640). Local Abbreviation start:=ArithmeticSeededGreedyReadback.start.
Local Abbreviation obs:=ArithmeticDevelopedClassifierPrefix.observers.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.
Lemma low_height:height(low(Var 0))=70. Proof. vm_compute;reflexivity. Qed.
Definition low_price G v:derives G(Le(low v)(iterate 70 v)).
Proof. apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticSubstitutionModelRecovery.syntax_limit_subst low_height);apply reflexive. Qed.
Definition identity_price G v:derives G(Le(ArithmeticStandardBounds.limit(low v))(small v)).
Proof. change (small v) with (iterate (72+70)v);rewrite iterate_add;apply(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticStandardBounds.limit_subst ArithmeticCountedSquareHeight.path_height),low_price. Qed.
Definition chains G Q v n k u t h T X (mq:derives G(conditions Q))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (cut:derives G(Le k n))(scope0:scoped G n u)(nn:derives G(Le n v))(uu:derives G(Le u v))(rd:derives G(read Q(Succ n)t h T))
 (go:forall J f i,mv G J f->derives J(Le i(rn f h))->derives J(pkg(small(rn f v))(rn f n)(rn f k)(rn f u)(rn f u)Zero(rn f t)i(rn f T))->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(ArithmeticProjectedRawInput.fresh G(low v)X);intros J f I m model0;rewrite ArithmeticSubstitutionModelRecovery.syntax_limit_rename in model0.
 pose(su:=ArithmeticProjectedRawInput.small J(low(rn f v))I(rn f n)(rn f u)(rn f v)model0(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scope0)
 (successor_right _ _ _ (m _ nn))(successor_right _ _ _ (m _ uu))(reflexive _ _)).
 eapply(ArithmeticFusedSymbolicReadSubstitution.fresh J(small(rn f v)));intros K g R N H S m1 rows;rewrite iterate_rename,rename_term_comp in rows.
 pose(mg:=join _ _ _ _ _ m m1). pose(l:=fun i=>g(f i)). rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ mq)as mm;rewrite conditions_rename in mm. pose proof(mg _ rd)as rr;rewrite ArithmeticTypedSourcePackets.read_rename in rr.
 pose proof(m1 _ su)as ss;rewrite fact_rename in ss;cbn [map rename_term] in ss;rewrite ArithmeticSubstitutionModelRecovery.syntax_limit_rename,!rename_term_comp in ss.
 pose proof(m1 _ model0)as mi;rewrite model_rename in mi;cbn [rename_term] in mi;rewrite ArithmeticSubstitutionModelRecovery.syntax_limit_rename,rename_term_comp in mi.
 pose(V:=rn l v). pose(W:=small V). pose(P:=rename_parameters l Q).
 assert(sz:derives K(Le(low V)W))by(eapply transitive;[apply low_price|apply height_monotone;lia]).
 assert(readsize:derives K(Le(ArithmeticReadbackCommonChain.limit(syntax_bound P)(normal_bound P))W)).
 { eapply transitive;[exact(ArithmeticSourceSubstitutionReadbackPrice.base_bound K P V(mg _ cs)(mg _ cn))|apply height_monotone;lia]. }
 pose(sid:=ArithmeticStandardIdentity.identity K(low V)(rn g I)W N(Succ W)H W S(rn l n)(rn l u)mi (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ rows)
 (ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ rows)(identity_price _ V)(identity_price _ V)ss).
 pose(sr:=ArithmeticModelCarrier.original_fact K(low V)W(rn g I)R Scope[rn l n;rn l u]sz mi(ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ rows)ss).
 pose(input:=and_intro _ _ _ (original_model _ _ mm)(and_intro _ _ _ (normal_model _ _ mm)rr)).
 pose(hist:=ArithmeticReadbackCommonChain.export K _ _ _ _ W R N H S(Succ(rn l n))(rn l t)(rn l h)(rn l T)input rows(ArithmeticUniformSubstitutionReadback.readback_capacity _ _ _ _ readsize)).
 eapply(ArithmeticFusedPathDeclarationReadCut.counted K W R N H S(rn l n)(rn l k)(rn l u)(rn l t)(rn l h)(rn l T)_ rows(mg _ cut)hist sr sid).
 intros M a i m2 limit pack;rewrite ArithmeticDomainSyntax.rename_formula_comp;unfold W,V,l in pack,limit;rewrite iterate_rename in pack;repeat rewrite rename_term_comp in pack;repeat rewrite rename_term_comp in limit.
 exact(go M _ i(join _ _ _ _ _ mg m2)limit pack).
Qed.
Definition covered G v:derives G(ArithmeticStandardChainSyntax.covers(large v)(C.common(small v))(C.normal(small v))(C.path(small v))(C.standard(small v))).
Proof.
 assert(x:derives G(Le(ArithmeticSubstitutionSquareCapacity.limit(small v))(large v))).
 {eapply transitive;[exact(ArithmeticCountedSquareHeight.square G(small v))|rewrite <-iterate_add;apply height_monotone;lia]. }
 exact(and_right _ _ _ (and_right _ _ _ (ArithmeticSubstitutionSquareCapacity.from_bound G(small v)(large v)x))).
Qed.
Definition offer G v n x h y X:=forall J f R N H S j,mv G J f->derives J(Le j(rn f h))->
 derives J(start(obs(large(rn f v))R N H S)(rn f n)(rn f x)j(rn f y))->derives J(rename_formula f X).
Definition carry G v n x h y X J f (m:mv G J f)(go:offer G v n x h y X):offer J(rn f v)(rn f n)(rn f x)(rn f h)(rn f y)(rename_formula f X).
Proof. intros K g R N H S j m1 cost seed;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in cost;repeat rewrite rename_term_comp in seed.
 exact(go K _ R N H S j(join _ _ _ _ _ m m1)cost seed). Qed.
Definition at_point G v n k u t T i D V R N H S a b mass h I M I1 M1 x y X (limit:derives G(Le i h))
 (s0:derives G(pt(small v)n k u u Zero t i T D V R N H S a b mass))(mx:derives G(mod0 I M))(sx:derives G(sub I M k u t x))
 (my:derives G(mod0 I1 M1))(sy:derives G(sub I1 M1 k u T y))(scx:scoped G n x)(nx:derives G(Le n(iterate 153 v)))(xx:derives G(Le x(iterate 153 v)))
 (go:offer G v n x h y X):derives G X.
Proof.
 pose(W:=small v). assert(mr:derives G(mod0(C.sub W)D))by field s0.
 assert(sub0:derives G(sub(C.sub W)D k u t a))by field s0. assert(sub1:derives G(sub(C.sub W)D k u T b))by field s0.
 pose(ea:=ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ _ _ _ _ _ mr mx sub0 sx). pose(eb:=ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ _ _ _ _ _ mr my sub1 sy).
 assert(ch:derives G(chain(C.common W)(C.normal W)(C.path W)(C.standard W)R N H S))by(unfold chain;repeat first[solve[field s0]|apply and_intro]).
 eapply (ArithmeticFusedSymbolicReadPath.open_count G W S n a b i mass X);[field s0|];intros J f j m cost run.
 assert(std0:derives J(path(rn f(C.standard W))(rn f S)(rn f n)(rn f x)j(rn f y)))by
 (eapply ArithmeticFactTransport.transport;[|exact run];repeat first [split|exact tt|apply eq_reflexivity|exact(m _ ea)|exact(m _ eb)]).
 eapply(ArithmeticFusedSymbolicReadSubstitution.fresh J(large(rn f v)));intros K g R0 N0 H0 S0 m1 cm;rewrite iterate_rename,rename_term_comp in cm.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose(mg:=join _ _ _ _ _ m m1). pose(l:=fun i=>g(f i)).
 pose proof(mg _ ch)as hh;rewrite ArithmeticStandardChainSyntax.chain_rename in hh.
 pose proof(m1 _ std0)as ss;rewrite ArithmeticStandardProgram.fact_rename,!rename_term_comp in ss.
 pose proof(mg _ (covered G v))as limits;rewrite ArithmeticStandardChainSyntax.covers_rename,iterate_rename in limits.
 eapply(go K l R0 N0 H0 S0(rn g j)mg);[pose proof(m1 _ cost)as c;cbn [rename_formula] in c;rewrite rename_term_comp in c;exact(transitive _ _ _ _ c(mg _ limit))|].
 apply and_intro;[exact cm|apply and_intro].
 - eapply(ArithmeticProjectedRawInput.small K(large(rn l v))R0(rn l n)(rn l x)(iterate 153(rn l v)));[exact(ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ cm)|
 exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ mg scx)|apply successor_right;rewrite <-iterate_rename;exact(mg _ nx)|apply successor_right;rewrite <-iterate_rename;exact(mg _ xx)|].
 eapply transitive;[apply low_price|rewrite <-iterate_add;apply height_monotone;lia].
 - exact(ArithmeticStandardChainTransport.standard_fact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hh cm limits ss).
Qed.
Theorem bounded G Q v n k u t h T I M I1 M1 x y X (mq:derives G(conditions Q))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (cut:derives G(Le k n))(scope0:scoped G n u)(nn:derives G(Le n v))(uu:derives G(Le u v))(rd:derives G(read Q(Succ n)t h T))
 (mx:derives G(mod0 I M))(sx:derives G(sub I M k u t x))(my:derives G(mod0 I1 M1))(sy:derives G(sub I1 M1 k u T y))(scx:scoped G n x)(xx:derives G(Le x(iterate 153 v)))
 (go:offer G v n x h y X):derives G X.
Proof.
 eapply(chains G Q v n k u t h T X mq cs cn cut scope0 nn uu rd);intros J f i m lim pack.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact pack];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?P::?K) _=>pose(m1:=ArithmeticSourceModelWitnesses.under_block 9 J(ArithmeticConstructedSubstitutionSyntax.storage(small(rn f v)))P);pose(pt0:=here K P)end.
 pose(g:=fun i=>9+i). pose(mg:=join _ _ _ _ _ m m1). pose(l:=fun i=>g(f i)). rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ mx)as mt;rewrite model_rename in mt. pose proof(mg _ my)as mt1;rewrite model_rename in mt1.
 pose proof(mg _ sx)as ss;rewrite fact_rename in ss. pose proof(mg _ sy)as ss1;rewrite fact_rename in ss1.
 assert(ni:derives G(Le n(iterate 153 v)))by(eapply transitive;[exact nn|apply increasing]).
 pose proof(m1 _ lim)as cost;cbn [rename_formula] in cost;rewrite rename_term_comp in cost.
 eapply (at_point _ (rn l v) (rn l n) (rn l k) (rn l u) (rn l t) (rn l T) (rn g i) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[exact cost|refine (eq_rect _ (derives _) pt0 _ _);unfold ArithmeticClauseFormula.ArithmeticClauseFormula.up;rewrite iterate_rename;repeat rewrite rename_term_comp;reflexivity|exact mt|exact ss|exact mt1|exact ss1|exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ mg scx)|
 rewrite <-iterate_rename;exact(mg _ ni)|rewrite <-iterate_rename;exact(mg _ xx)|exact(carry _ _ _ _ _ _ _ _ _ mg go)].
Qed.
End ArithmeticFusedPathDeclarationPrefixPrice.
Print Assumptions ArithmeticFusedPathDeclarationPrefixPrice.bounded.
