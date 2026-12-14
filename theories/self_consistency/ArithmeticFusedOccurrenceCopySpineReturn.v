(** Arbitrary prices offered to a variable-headed spine add no
    obligations at a lambda return. This works for any previous
    source query and therefore composes with other strict extensions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticLiftedPassRows
 ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopySpineSplit ArithmeticFusedOccurrenceCopySpineDemand
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineRegistered ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpineReturn.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation pass:=ArithmeticLiftedPassRows.edge. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation base:=ArithmeticFusedOccurrenceCopyShiftQuery.base.
Local Abbreviation grant:=ArithmeticFusedOccurrenceCopySpineDemand.motive. Local Abbreviation carrier:=ArithmeticFusedOccurrenceCopySpineDemand.carrier. Local Abbreviation answers:=ArithmeticFusedOccurrenceCopyMotive.answers.
Theorem recover G Q p q n t l u a d g h i j(R:derives G(ready p q))(E:derives G(pass p n t l u a))(O:derives G(entry(pars p)d n t l g h))
 (ret:derives G(shape true u))(H:derives G(key(fixed(grant Q))true p n t l i j)):derives G(key(fixed Q)true p n t l i j).
Proof.
 pose(B:=fun k=>ArithmeticRankedCompactRows.field G(pars p)d n t l g h k O).
 pose(hit:=ArithmeticFusedOccurrenceCopyShiftQuery.extract G(grant Q)p n t l i j(B 1)(B 2)(B 3)H).
 pose(data:=ArithmeticFusedOccurrenceCopySpineSplit.split G Q p q n t l i j(B 1)(B 2)(B 3)R hit).
 eapply or_elim;[exact(classical G(shape true t))| |].
 - apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;eapply(ArithmeticFusedOccurrenceCopyCanonicalQuery.read_lambda _ (base(grant Q)));[apply under;exact H|apply here].
 - apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply ArithmeticFusedOccurrenceCopyShiftQuery.enter|apply here].
   eapply or_elim;[apply under;exact data|apply false_elim|apply here].
   eapply imp_elim;[eapply(ArithmeticFusedOccurrenceCopySpineClosed.no_lambda _ (carrier p)u)|do 2 apply under;exact ret].
   eapply(ArithmeticFusedOccurrenceCopySpineRegistered.sweep _ p q n t l u a);[do 2 apply under;exact R|do 2 apply under;exact E|apply here].
Qed.
Theorem response G Q p q n t l u a d g h(R:derives G(ready p q))(E:derives G(pass p n t l u a))(O:derives G(entry(pars p)d n t l g h))
 (old:derives G(answers(fixed Q)p n t l u a)):derives G(answers(fixed(grant Q))p n t l u a).
Proof.
 apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros J f i j mv bi bj granted;apply imp_intro.
 pose(L:=shape true(rn f u));pose(m:=fun X(v:derives G X)=>under _ L _(mv _ v)).
 pose proof(m _ R)as r;rewrite ArithmeticLiftedPassStorage.ready_ren in r;pose proof(m _ E)as e;rewrite ArithmeticLiftedPassInvariant.graph_ren in e.
 pose proof(m _ O)as o;unfold entry in o;cbn [pars]in o;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticUniformStampObservers.rank_ren in o.
 pose(k:=recover (L::J)Q(ren f p)(ren f q)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f d)(rn f g)(rn f h)i j r e o(here J L)(under _ _ _ granted)).
 pose proof(m _ old)as price;unfold answers in price;rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren in price.
 eapply imp_elim;[eapply ArithmeticFusedOccurrenceCopyRequests.use;[exact price|apply under;exact bi|apply under;exact bj|exact k]|apply here].
Qed.
End ArithmeticFusedOccurrenceCopySpineReturn.
Print Assumptions ArithmeticFusedOccurrenceCopySpineReturn.response.
