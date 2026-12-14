(** A product returning a literal sort has exactly the successor of its
    domain grade. Consequently two such products with the same grade
    have domains formed at the same sort, in unrelated contexts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticNormalizedProgram ArithmeticRankStampGrade
 ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticNaturalFunctionality ArithmeticNaturalInjectivity ArithmeticMaximumFunctionality ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticTypingInversion ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticFactTransport ArithmeticTypingFunctionality ArithmeticCallCongruence.
Module ArithmeticFusedPathDeclarationProductSuccessor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition domain G Q n D A b g X (mq:derives G(conditions Q))(form:derives G(ty Q n D(pi A(srt b))(srt g)))
 (go:forall J f c i,mv G J f->derives J(ty(rename_parameters f Q)(rn f n)(rn f D)(rn f A)(srt c))->derives J(num(rename_parameters f Q)c i)->
 derives J(num(rename_parameters f Q)(rn f g)(Succ i))->derives J(rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact(ArithmeticTypingInversion.typing_invert G TPi _ _ _ _ _ n D _ (srt g)(normal_model _ _ mq)form)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise. pose(f:=fun i=>12+i). pose(P:=rename_parameters f Q).
 match goal with |-derives (?F::?K) _=>pose(J:=F::K);pose(m:=ArithmeticSourceModelWitnesses.under_block 12 G(normal_bound Q)F);pose(actual:=here K F)end.
 pose(xs:=[n;D;pi A(srt b);srt g]). pose(args:=ArithmeticRelativeHornArguments.argument J typing_product (syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(slot Typing)[Var 0;Var 1;pi(Var 2)(Var 3);srt(Var 10)]xs).
 pose(en:=args 0 eq_refl actual). pose(ec:=args 1 eq_refl actual). pose proof(args 2 eq_refl actual)as subj;pose proof(args 3 eq_refl actual)as cls.
 cbn[nth xs]in subj,cls;unfold ArithmeticClauseFormula.up in subj,cls;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in subj;rewrite ArithmeticArgumentPruning.unary_rename in cls.
 pose(dom:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ subj). pose(cod:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ subj). pose(g0:=ArithmeticTreeDeductions.unary_injective _ _ _ _ cls).
 pose(rec:=ArithmeticRelativeHornArguments.recursive_premise J typing_product(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(query Typing xs)).
 pose(ex:=ArithmeticRelativeHornArguments.external_premise J typing_product(syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(query Typing xs)).
 pose(ta:=rec 0(slot Typing)[Var 0;Var 1;Var 2;srt(Var 6)]ltac:(cbn;lia)eq_refl actual). pose(tb:=rec 2(slot Typing)[Succ(Var 0);xt(Var 1)(Var 4);Var 3;srt(Var 8)]ltac:(cbn;lia)eq_refl actual).
 pose(na:=ex 0 Natural[Var 6;Var 7]ltac:(cbn;lia)eq_refl actual). pose(nb:=ex 1 Natural[Var 8;Var 9]ltac:(cbn;lia)eq_refl actual).
 pose(ng:=ex 2 Natural[Var 10;Var 11]ltac:(cbn;lia)eq_refl actual). pose(maximum:=ex 3 Maximum[Succ(Var 7);Var 9;Var 11]ltac:(cbn;lia)eq_refl actual).
 pose proof(m _ mq)as mp;rewrite conditions_rename in mp. assert(st:derives J(ty P(Succ(Var 0))(xt(Var 1)(Var 4))(srt(rn f b))(srt(Var 8))))by(eapply ArithmeticFactTransport.transport;[|exact tb];eqs).
 pose(zero_rank:=ArithmeticRankStampGrade.sort_value J P(Succ(Var 0))(xt(Var 1)(Var 4))(rn f b)(Var 8)(Var 9)mp(and_intro _ _ _ st nb)).
 pose(max0:=ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (original_model _ _ mp)maximum).
 pose(z:=ArithmeticMaximumFunctionality.antisymmetric J(Var 11)(Succ(Var 7))
 (ArithmeticMaximumFunctionality.least _ _ _ _ _ max0(reflexive _ _)(left_equality _ _ _ _ (symmetry _ _ _ zero_rank)(zero _ _)))(and_left _ _ _ max0)).
 eapply(go J f(Var 6)(Var 7)m);[eapply ArithmeticFactTransport.transport;[|exact ta];eqs|exact na|eapply ArithmeticFactTransport.transport;[|exact ng];eqs].
Qed.
Definition numerical G Q n D A b g c i (mq:derives G(conditions Q))(form:derives G(ty Q n D(pi A(srt b))(srt g)))(child:derives G(ty Q n D A(srt c)))(value:derives G(num Q c i)):
 derives G(num Q g(Succ i)).
Proof.
 eapply(domain G Q n D A b g _ mq form);intros J f h j m sorted count larger;unfold num in *;rewrite fact_rename.
 pose proof(m _ mq)as mp;rewrite conditions_rename in mp. pose proof(m _ child)as ch;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in ch.
 pose(eq:=ArithmeticTypingFunctionality.grade_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ mp)(normal_model _ _ mp)sorted ch).
 pose proof(m _ value)as v;rewrite fact_rename in v. assert(here0:derives J(num(rename_parameters f Q)(rn f c)j))by(eapply ArithmeticFactTransport.transport;[|exact count];eqs).
 pose(same:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ (original_model _ _ mp)here0 v). eapply ArithmeticFactTransport.transport;[|exact larger];repeat first[split|exact tt|apply eq_reflexivity|apply successor;exact same].
Qed.
Theorem transfer G Q n D A b m C U a g c i (mq:derives G(conditions Q))(one:derives G(ty Q n D(pi A(srt b))(srt g)))(two:derives G(ty Q m C(pi U(srt a))(srt g)))
 (child:derives G(ty Q n D A(srt c)))(value:derives G(num Q c i)):derives G(ty Q m C U(srt c)).
Proof.
 pose(source:=numerical G Q n D A b g c i mq one child value). eapply(domain G Q m C U a g _ mq two);intros J f h j move sorted count larger;
 rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(move _ mq)as mp;rewrite conditions_rename in mp. pose proof(move _ source)as sv;pose proof(move _ value)as v;unfold num in sv,v;rewrite fact_rename in sv,v.
 pose(succs:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ (original_model _ _ mp)larger sv).
 assert(eq:derives J(Eq j(rn f i)))by(eapply imp_elim;[apply arithmetic,successor_injective|exact succs]).
 assert(vj:derives J(num(rename_parameters f Q)h(rn f i)))by(eapply ArithmeticFactTransport.transport;[|exact count];eqs).
 pose(tags:=ArithmeticNaturalInjectivity.natural_injective _ _ _ _ _ _ (original_model _ _ mp)vj v).
 eapply ArithmeticFactTransport.transport;[|exact sorted];repeat first[split|exact tt|apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact tags]].
Qed.
End ArithmeticFusedPathDeclarationProductSuccessor.
Print Assumptions ArithmeticFusedPathDeclarationProductSuccessor.transfer.
