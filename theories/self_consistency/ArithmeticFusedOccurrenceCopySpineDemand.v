(** A caller may ask a variable-headed operator, at any grade pair,
    even after a binder is removed. The base request for all other
    typed origins remains available. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticLiftedPassSupply ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticFusedOccurrenceCopyRootedLayer ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopySpineClosed ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineDemand.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation loc:=ArithmeticFusedOccurrenceCopyActiveLayer.location.
Definition carrier(p:fs):=ArithmeticLiftedPassStorage.size p(p 11).
Definition eligible p t:=inert(carrier p)t.
Lemma eligible_ext p q t(E:forall i,p i=q i):eligible p t=eligible q t.
Proof. unfold eligible,carrier,ArithmeticLiftedPassStorage.size,ArithmeticLiftedPassStorage.bound,ArithmeticUniformStampObservers.rank_size;repeat rewrite E;reflexivity. Qed.
Lemma eligible_ren p t f:rename_formula f(eligible p t)=eligible(ren f p)(rn f t).
Proof. unfold eligible,carrier;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,ArithmeticLiftedPassStorage.size_ren;reflexivity. Qed.
Lemma eligible_sub p t f:subst_formula f(eligible p t)=eligible(sub f p)(st f t).
Proof. unfold eligible,carrier;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_sub,ArithmeticLiftedPassSupply.size_sub;reflexivity. Qed.
Definition query Q p d n t l i j:=Or(test Q p d n t l i j)(And(Eq d Zero)(eligible p t)).
Definition motive Q:=ArithmeticRankedOccurrenceInduction.Motive(query Q)
 (fun p d n t l i j=>ltac:(unfold query;apply bounded_or;[apply ArithmeticRankedOccurrenceInduction.test_bounded|apply bounded_and;[apply bounded_eq|apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded]]))
 (fun p q d n t l i j E=>ltac:(unfold query;rewrite(eligible_ext p q t E),(ArithmeticRankedOccurrenceInduction.test_ext Q p q _ _ _ _ _ _ E);reflexivity))
 (fun p d n t l i j f=>ltac:(unfold query;cbn [rename_formula];rewrite eligible_ren,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity))
 (fun p d n t l i j f=>ltac:(unfold query;cbn [subst_formula];rewrite eligible_sub,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity)).
Theorem offer G Q p d n t l g h i j(E:derives G(entry(pars p)d n t l g h))(H:derives G(eligible p t)):derives G(key(fixed(motive Q))true p n t l i j).
Proof.
 pose(bs:=fun k=>ArithmeticRankedCompactRows.field G(pars p)d n t l g h k E).
 eapply(ArithmeticFusedOccurrenceCopyShiftQuery.source G(motive Q)p n t l i j(bs 1)(bs 2)(bs 3)).
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply or_right,and_intro;[apply eq_reflexivity|exact H]|exact(ArithmeticFusedOccurrenceCopySpineClosed.no_lambda G(carrier p)t H)].
Qed.
Theorem at_copy G Q p cb P s r v z f x j i fl xl d gf hf gx hx k y l g
 (L:loc G(fixed(motive Q))p cb P s r false v z f x j i fl xl d gf hf gx hx k y l g)
 (H:derives G(eligible p(z 2))):ArithmeticFusedOccurrenceCopyActiveLayer.route G(fixed(motive Q))p false v z f x j i fl xl gx.
Proof.
 destruct L as [cur kids old left right act select copied];apply imp_intro;apply under;eapply offer;[destruct v;exact(fst kids)|exact H].
Qed.
End ArithmeticFusedOccurrenceCopySpineDemand.
Print Assumptions ArithmeticFusedOccurrenceCopySpineDemand.at_copy.
