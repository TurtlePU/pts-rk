(** A physical zero-budget node can be offered to a caller at any
    requested pair. For the original price filter every new such seed
    is in the fixed normal-source class. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalClass ArithmeticDevelopedNormalSupply ArithmeticDevelopedFilteredSeeds ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedNormalDemand.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation canon:=ArithmeticFusedOccurrenceCopyCanonicalQuery.motive.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation normal:=ArithmeticDevelopedNormalClass.normal. Local Abbreviation inc:=ArithmeticDevelopedNormalClass.included. Local Abbreviation cap:=ArithmeticDevelopedNormalObserver.carrier.
Local Abbreviation bank:=ArithmeticDevelopedNormalObserver.observer. Local Abbreviation obs:=ArithmeticUniformStampObservers.models. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Definition query Q p d n t l i j:=Or(test Q p d n t l i j)(And(Eq d Zero)(normal(rank p)(p 4)n t l)).
Definition motive Q:=ArithmeticRankedOccurrenceInduction.Motive(query Q)
 (fun p d n t l i j=>ltac:(unfold query;apply bounded_or;[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply bounded_and;[apply bounded_eq|apply ArithmeticBoundedQuantifierBlocks.exists_bounded,ArithmeticCheckerFacts.fact_bounded]]))
 (fun p q d n t l i j E=>ltac:(unfold query;rewrite(ArithmeticRankedOccurrenceInduction.test_ext Q p q _ _ _ _ _ _ E);unfold rank;repeat rewrite E;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold query;cbn [rename_formula];rewrite ArithmeticRankedOccurrenceInduction.test_rename,ArithmeticDevelopedNormalClass.normal_ren,ArithmeticUniformStampObservers.rank_ren;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold query;cbn [subst_formula];rewrite ArithmeticRankedOccurrenceInduction.test_subst,ArithmeticDevelopedNormalClass.normal_sub,ArithmeticUniformSweepActions.rank_sub;reflexivity)).
Definition offer G Q p n t l g h i j(E:derives G(ent(pars p)Zero n t l g h))(N:derives G(Not(shape true t))):derives G(key(fixed(motive Q))true p n t l i j).
Proof.
 pose(bounds:=fun k=>ArithmeticRankedCompactRows.field G(pars p)Zero n t l g h k E).
 apply(ArithmeticFusedOccurrenceCopyShiftQuery.source G(motive Q)p n t l i j(bounds 1)(bounds 2)(bounds 3)).
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply or_right,and_intro;[apply eq_reflexivity|eapply(ArithmeticDevelopedNormalClass.pack G(rank p)(p 4)n t l g h E)]|exact N].
Defined.
Definition register G p R Z Y U T n t l g h(B:bank G p R Z Y U T)(M:derives G(obs p))(E:derives G(ent(pars p)Zero n t l g h)):derives G(normal(cap p)Z n t l).
Proof.
 pose(sc:=ArithmeticDevelopedNormalObserver.scope G p R Z Y U T Zero n t l g h B M E).
 apply(ArithmeticDevelopedNormalClass.pack G(cap p)Z n t l g h);eapply(ArithmeticDevelopedNormalObserver.shrink G p R Z Y U T (rank p)(p 3)(Succ(p 1))(p 4)n t l g h B).
 - exact(and_left _ _ _ (and_right _ _ _ M)).
 - exact E.
 - exact sc.
 - exact(ArithmeticRankedCompactRows.field G(pars p)Zero n t l g h 3 E).
Defined.
Definition inside G p R Z Y U T n t l(B:bank G p R Z Y U T)(M:derives G(obs p))(N:derives G(normal(rank p)(p 4)n t l)):derives G(normal(cap p)Z n t l).
Proof.
 eapply(ArithmeticDevelopedNormalClass.open_normal G(rank p)(p 4)n t l _ N);intros J f g h mv row.
 rewrite ArithmeticDevelopedNormalClass.normal_ren,ArithmeticDevelopedNormalSupply.carrier_ren;rewrite ArithmeticUniformStampObservers.rank_ren in row.
 eapply(register J(ren f p)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T)(rn f n)(rn f t)(rn f l)g h(ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ mv B));[pose proof(mv _ M)as m;rewrite ArithmeticUniformStampObservers.models_ren in m;exact m|exact row].
Qed.
Definition seed G Q p R Z Y U T i j s(B:bank G p R Z Y U T)(M:derives G(obs p)):
 derives G(ArithmeticDevelopedFilteredSeeds.selected(motive Q)Q p(cap p)Z i j s).
Proof.
 apply imp_intro;unfold ArithmeticDevelopedFilteredSeeds.selected in *.
 eapply or_elim;[apply here|apply or_right,or_left,here|].
 match goal with |-derives (?A::?K) _=>pose(and0:=here K A)end.
 pose(old:=and_left _ _ _ and0).
 eapply or_elim;[exact old|apply or_right,or_right,and_intro;[apply here|apply under;exact(and_right _ _ _ and0)]|apply or_left,or_right].
 match goal with |-derives ?J _=>assert(b0:bank J p R Z Y U T)by(destruct B;constructor;do 3 apply under;assumption);
 eapply(inside J p R Z Y U T(s 0)(s 1)(s 2)b0)end;[do 3 apply under;exact M|eapply and_right;apply here].
Qed.
Theorem covers G Q p R Z Y U T i j (B:bank G p R Z Y U T)(M:derives G(obs p)):derives G(ArithmeticDevelopedFilteredSeeds.covers(motive Q)Q p(cap p)Z i j).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;pose(f:=fun k=>3+k);pose(m:=fun X(v:derives G X)=>ArithmeticBoundedQuantifierBlocks.push 3(rank p)G X v).
 assert(mv:ArithmeticSourceModelWitnesses.extends G(ArithmeticBoundedQuantifierBlocks.context 3(rank p)G)f)by exact m.
 unfold ArithmeticClauseFormula.up;rewrite ArithmeticDevelopedNormalSupply.carrier_ren.
 eapply(seed _ Q(ren f p)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T)(rn f i)(rn f j)Var(ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ mv B)).
 pose proof(mv _ M)as mp;rewrite ArithmeticUniformStampObservers.models_ren in mp;exact mp.
Qed.
End ArithmeticDevelopedNormalDemand.
Print Assumptions ArithmeticDevelopedNormalDemand.offer.
Print Assumptions ArithmeticDevelopedNormalDemand.covers.
