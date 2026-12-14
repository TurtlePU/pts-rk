(** Transport a counted hidden classifier from its actual one-development
    fork. The two components of the first product keep both their source
    standard paths and their separate residual developments. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticTypedEnvironmentSyntax ArithmeticOccurrenceVariableAction ArithmeticOccurrenceCopyDescent ArithmeticRetainedRouteSyntax ArithmeticLiftedPassConstructors ArithmeticFusedSymbolicSelectedFire ArithmeticOriginalApplicationOccurrences ArithmeticFusedSymbolicReadProduct ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticFactTransport
 ArithmeticProjectedRawInput ArithmeticBinaryConstructors ArithmeticSuperdevelopment ArithmeticSuperdevelopmentBinder ArithmeticWorkerBodyParallelProgram ArithmeticSourceModelWitnesses
 ArithmeticGuardedHeadStorePath ArithmeticFusedSymbolicClassifierHead ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicFiringProduct ArithmeticFusedZeroFrameProvider ArithmeticDomainSyntax.
Module ArithmeticFusedSymbolicResidualProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi).
Local Abbreviation store:=ArithmeticGuardedHeadStorePath.path. Local Abbreviation head_obs:=ArithmeticFusedSymbolicClassifierHead.observation.
Local Abbreviation advanced:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation single:=ArithmeticGuardedHeadStorePath.single.
Local Abbreviation hp:=ArithmeticHeadPathProgram.fact. Local Abbreviation std:=ArithmeticStandardProgram.fact. Local Abbreviation optional:=ArithmeticSuperdevelopmentBinder.observed.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain. Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Record exposed G n old new dom cod d:=Exposed {
 raw_bound:term;normal_bound:term;paths_bound:term;standard_bound:term;raw_table:term;normal_table:term;head_table:term;standard_table:term;
 source_models:derives G (chain raw_bound normal_bound paths_bound standard_bound raw_table normal_table head_table standard_table);
 left:term;right:term; source_count:term; left_count:term;right_count:term;
 source_price:derives G (Le (Add source_count(Add left_count right_count)) d);
 original_head:derives G (hp paths_bound head_table n old source_count(pi left right));
 original_domain:derives G (std standard_bound standard_table n left left_count dom);
 original_codomain:derives G (std standard_bound standard_table (Succ n)right right_count cod);
 left_after:term;right_after:term;actual_count:term;
 output:store G n new (pi left right) source_count (pi left_after right_after) actual_count;
 joint_price:derives G (Le (Add actual_count (Add left_count right_count))d);
 domain_edge:derives G (optional (ArithmeticGuardedHeadStorePath.super _ _ _ _ _ _ _ output)
 (ArithmeticGuardedHeadStorePath.developments _ _ _ _ _ _ _ output)n left left_after);
 codomain_edge:derives G (optional (ArithmeticGuardedHeadStorePath.super _ _ _ _ _ _ _ output)
 (ArithmeticGuardedHeadStorePath.developments _ _ _ _ _ _ _ output)(Succ n) right right_after) }.
Definition at_end G M A P V R N H T n old new dom cod d a b i j l y k Z
 (models:derives G (chain M A P V R N H T))(price:derives G (Le (Add i(Add j l)) d))
 (h:derives G (hp P H n old i(pi a b)))(ha:derives G (std V T n a j dom))(hb:derives G (std V T (Succ n)b l cod))
 (out0:store G n new (pi a b)i y k)(go:forall J f,mv G J f->exposed J (rn f n)(rn f old)(rn f new)(rn f dom)(rn f cod)(rn f d)->derives J (rename_formula f Z)):derives G Z.
Proof.
 destruct out0 as [S0 S1 D D1 U U1 C C1 ms md mn mh cost development head].
 eapply (ArithmeticSuperdevelopmentBinder.actual G false D S1 (Succ S0)D1 n a b y Z md development).
 intros J f m a' b' eq oa ob.
 pose proof (m _ h) as path0;rewrite ArithmeticHeadPathProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in path0.
 pose proof (m _ models) as m0;rewrite ArithmeticStandardChainSyntax.chain_rename in m0.
 pose proof (m _ ha) as pA;rewrite ArithmeticStandardProgram.fact_rename in pA.
 pose proof (m _ hb) as pB;rewrite ArithmeticStandardProgram.fact_rename in pB.
 pose proof (m _ head) as pr;rewrite ArithmeticHeadPathProgram.fact_rename in pr.
 pose proof (m _ development) as de;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,ArithmeticBinaryConstructors.binary_rename in de.
 pose proof (m _ ms) as s0;rewrite ArithmeticCheckerFacts.model_rename in s0.
 pose proof (m _ md) as s1;rewrite ArithmeticSuperdevelopment.model_rename in s1.
 pose proof (m _ mn) as m1;rewrite ArithmeticNormalizedFacts.model_rename in m1.
 pose proof (m _ mh) as h1;rewrite ArithmeticHeadPathProgram.model_rename in h1.
 assert (dv:derives J (pass (rn f D)(rn f D1)(rn f n)(pi (rn f a)(rn f b))(pi a' b'))) by
 (eapply ArithmeticFactTransport.transport;[|exact de];repeat first [split|apply eq_reflexivity|exact eq|exact tt]).
 assert (hd:derives J (hp (rn f C)(rn f C1)(rn f n)(rn f new)(rn f k)(pi a' b'))) by
 (eapply ArithmeticFactTransport.transport;[|exact pr];repeat first [split|apply eq_reflexivity|exact eq|exact tt]).
 pose (p1:=ArithmeticGuardedHeadStorePath.Path _ _ _ _ _ _ _ (rn f S0)(rn f S1)(rn f D)(rn f D1)(rn f U)(rn f U1)(rn f C)(rn f C1) s0 s1 m1 h1 (m _ cost) dv hd).
 eapply (go J f m);refine (Exposed _ _ _ _ _ _ _ (rn f M)(rn f A)(rn f P)(rn f V)(rn f R)(rn f N)(rn f H)(rn f T) m0 (rn f a)(rn f b)(rn f i)(rn f j)(rn f l) (m _ price) path0 pA pB a' b'(rn f k)p1 _ _ _).
 - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact (m _ cost)|exact (m _ price)].
 - exact oa.
 - exact ob.
Qed.
Definition selected (one:single) G n B v old new dom cod d Z (edge:advanced G n B v old new)(heads:head_obs G n old dom cod d)
 (go:forall J f,mv G J f->exposed J (rn f n)(rn f old)(rn f new)(rn f dom)(rn f cod)(rn f d)->derives J (rename_formula f Z)):derives G Z.
Proof.
 destruct heads as [M A P V R N H T models a b i j l price h ha hb].
 destruct edge as [raw rawT mr val F S E ms me step scope sn].
 eapply (ArithmeticGuardedHeadStorePath.transport one G M R P H A N F F S E n old i (pi a b) new Z
 (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ models)(ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ models)
 (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ models) ms me scope h step).
 intros J f m y k residual;rewrite ArithmeticBinaryConstructors.binary_rename in residual.
 pose proof (m _ h) as p0;rewrite ArithmeticHeadPathProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in p0.
 pose proof (m _ ha) as a0;rewrite ArithmeticStandardProgram.fact_rename in a0. pose proof (m _ hb) as b0;rewrite ArithmeticStandardProgram.fact_rename in b0.
 pose proof (m _ models) as models0;rewrite ArithmeticStandardChainSyntax.chain_rename in models0.
 eapply (at_end _ _ _ _ _ _ _ _ _ _ _ (rn f new) _ _ _ _ _ _ _ _ y k _ models0 (m _ price) p0 a0 b0 residual).
 intros K g more output0;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in output0.
 exact (go K _ (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m more) output0).
Qed.
Import ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation mod W R:=(model W R (Succ W)).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation env:=(binary GExtend).
Local Abbreviation var:=(unary TVar).
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pass0:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation fire:=ArithmeticFusedSymbolicSelectedFire.joined.
Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation copies:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num.
Theorem at_firing (one:single) G X K p n E A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab Z
 (mp:derives G (conditions(obs X)))(mk:derives G (copies K))(idx:derives G (num K c Zero))
 (src:derives G (origin X (Succ n)(env E (pi A B))(var c)x (pi U V) s))(hu:derives G (typed (obs X) n E (lam A body)(pi A B)))
 (T:derives G (tables(pass0 p)))(M:derives G (mod ((pass0 p)3)((pass0 p)2)))
 (hit:derives G (fire p K Zero (lam A body) weight x xl outer t tag z n body r k m u a x0 b0 y b v lab))
 (go:forall J f old new terminal dom cod lift,mv G J f->
 advanced J (rn f n)(rn f B)(rn f v) old new->
 ArithmeticFusedSymbolicReadProduct.product J (rn f n)(rn f(lam A body))(rn f(s 6))(rn f U)(rn f V)(rn f(s 7))old terminal dom cod lift->
 exposed J (rn f n)old new dom cod (rn f(s 7))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicClassifierHead.at_firing G X K p n E A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab Z mp mk idx src hu T M hit).
 intros J f old new terminal dom cod lift m0 ad pr hd;eapply (selected one _ _ _ _ _ _ _ _ _ _ ad hd).
 intros K1 g more price0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ more ad) as a1;repeat rewrite rename_term_comp in a1.
 pose proof (ArithmeticFusedSymbolicClassifierHead.product_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ more pr) as p1;repeat rewrite rename_term_comp in p1.
 repeat rewrite rename_term_comp in price0;exact (go K1 _ _ _ _ _ _ _ (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m0 more) a1 p1 price0).
Qed.
End ArithmeticFusedSymbolicResidualProduct.
Print Assumptions ArithmeticFusedSymbolicResidualProduct.at_firing.
