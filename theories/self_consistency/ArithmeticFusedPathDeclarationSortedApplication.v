(** A sort-valued application has a rank-zero codomain. Its codomain
    cannot be a product or a lambda, even when its normality was only
    available in a different checker from the original typing table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticRankStampGrade ArithmeticTypingLeafValues ArithmeticNaturalFunctionality ArithmeticTreeDeductions
 ArithmeticSuccessorDeductions ArithmeticMaximumFunctionality ArithmeticSortedHeadExclusion ArithmeticTypedSourceLeafPackets ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticTypingInversion ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticSourceModelWitnesses ArithmeticDiscreteOrder ArithmeticFactTransport
 ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedPathDeclarationSortedApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Module C:=ArithmeticFusedPathDeclarationApplicationSource.ArithmeticFusedPathDeclarationApplicationSource.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort).
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition positive G Q n D A B c v (mq:derives G(conditions Q))(g:derives G(ArithmeticTypedSourcePackets.nat_value Q c v))
 (typed:derives G(ty Q n D(pi A B)(srt c))):derives G(Le(Succ Zero)v).
Proof.
 eapply ArithmeticRelativeHornCases.run;[|exact(ArithmeticTypingInversion.typing_invert G TPi _ _ _ _ _ n D _ (srt c)(normal_model _ _ mq)typed)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise.
 pose(f:=fun i=>12+i). pose(P:=rename_parameters f Q). pose(xs:=[n;D;pi A B;srt c]).
 match goal with |- derives (?F::?D) _=>pose(J:=F::D);pose(m:=ArithmeticSourceModelWitnesses.under_block 12 G(normal_bound Q)F);pose(row:=here D F)end.
 pose proof(ArithmeticRelativeHornArguments.argument J typing_product _ _ _ _ (slot Typing)[Var 0;Var 1;pi(Var 2)(Var 3);srt(Var 10)]xs 3 eq_refl row)as cls;
 cbn [nth xs]in cls;unfold ArithmeticClauseFormula.up in cls;rewrite ArithmeticArgumentPruning.unary_rename in cls.
 pose(same:=ArithmeticTreeDeductions.unary_injective _ _ _ _ cls).
 pose(external:=ArithmeticRelativeHornArguments.external_premise J typing_product (syntax_table Q)(Succ(syntax_bound Q))(normal_table Q)(Succ(normal_bound Q))(query Typing xs)).
 pose(num:=external 2 Natural[Var 10;Var 11]ltac:(cbn;lia) eq_refl row).
 pose(max0:=external 3 Maximum[Succ(Var 7);Var 9;Var 11]ltac:(cbn;lia) eq_refl row).
 pose proof(m _ mq)as mq1;rewrite conditions_rename in mq1. pose(mr:=original_model _ _ mq1).
 pose proof(m _ g)as known;unfold ArithmeticTypedSourcePackets.nat_value in known;rewrite fact_rename in known.
 assert(num':derives J(fact(syntax_table P)(Succ(syntax_bound P))Natural[rn f c;Var 11]))by(eapply ArithmeticFactTransport.transport;[|exact num];eqs).
 pose(eq:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ mr num' known).
 pose(left:=and_left _ _ _ (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ mr max0)).
 eapply right_equality;[exact eq|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact left]].
Qed.
Definition zero G Q N j n D f arg grade U B c cv d dv x h p
 (mq:derives G(conditions Q))(src:derives G(C.mixture Q N j n D f arg(srt grade)U B c cv d dv x h p)):derives G(And(Eq d(nc 0))(Eq dv Zero)).
Proof.
 pose(res:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ src))))).
 pose(sorted:=and_left _ _ _ (and_left _ _ _ res)).
 pose(code:=ArithmeticTreeDeductions.unary_injective _ _ _ _ (ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mq)sorted)).
 apply and_intro;[apply symmetry;exact code|eapply ArithmeticRankStampGrade.sort_value;[exact mq|apply and_intro;[exact sorted|field src]]].
Qed.
Theorem excludes G Q N j n D f arg grade U B c cv d dv x h p a b (lambda:bool)
 (mq:derives G(conditions Q))(src:derives G(C.mixture Q N j n D f arg(srt grade)U B c cv d dv x h p)):
 derives G(Not(Eq B(if lambda then lam a b else pi a b))).
Proof.
 pose(orig:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ src))))).
 pose(z:=and_right _ _ _ (zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq src)).
 apply imp_intro. destruct lambda.
 - eapply(ArithmeticSortedHeadExclusion.lambda _ Q(Succ n)(xt D U)a b d);[apply under;exact mq|eapply ArithmeticFactTransport.transport;[|apply under;exact orig];repeat first[split|exact tt|apply eq_reflexivity|apply here]].
 - eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible _ Zero)|]. eapply right_equality;[apply under;exact z|].
   eapply(positive _ Q(Succ n)(xt D U)a b d dv);[apply under;exact mq|apply under;field src|eapply ArithmeticFactTransport.transport;[|apply under;exact orig];repeat first[split|exact tt|apply eq_reflexivity|apply here]].
Qed.
End ArithmeticFusedPathDeclarationSortedApplication.
Print Assumptions ArithmeticFusedPathDeclarationSortedApplication.excludes.
