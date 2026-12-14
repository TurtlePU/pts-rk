(** Granting every physically normal neutral operator every price
    cannot add an obligation at a lambda-returning beta. A caller
    facing such a return already had its query before the grant. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticRankedOccurrenceInduction ArithmeticRankedCompactRows ArithmeticRankedRedexCases ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticLiftedPassStorage ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant
 ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyHead
 ArithmeticDevelopedFilterHistory ArithmeticDevelopedNormalDemand ArithmeticDevelopedNormalClass ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedNormalReturn.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation grant:=ArithmeticDevelopedNormalDemand.motive. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation seen:=ArithmeticLiftedPassRows.edge. Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation ans:=ArithmeticFusedOccurrenceCopyMotive.answers.
Local Abbreviation rn:=rename_term. Local Abbreviation bank:=ArithmeticDevelopedNormalObserver.observer.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Theorem recover G Q p q R Z Y U T i j n t l u a d g h (B:bank G p R Z Y U T)(mp:derives G(models p))(pass:derives G(ready p q))(e:derives G(seen p n t l u a))
 (before:derives G(row p d n t l g h))(old:derives G(Not(shape true t)))(returned:derives G(shape true u))(issued:derives G(key(fixed(grant Q))true p n t l i j)):
 derives G(key(fixed Q)true p n t l i j).
Proof.
 pose(bounds:=fun k=>ArithmeticRankedCompactRows.field G(pars p)d n t l g h k(and_left _ _ _ before)).
 pose(hit:=ArithmeticFusedOccurrenceCopyShiftQuery.extract G(grant Q)p n t l i j(bounds 1)(bounds 2)(bounds 3)issued).
 pose(excluded:=ArithmeticDevelopedNormalClass.changed_head G p q R Z Y U T n t l u a B pass e old returned).
 pose(prior:=ArithmeticDevelopedFilterHistory.reduce G(grant Q)Q p q R Z Y U T i j n t l B mp pass(ArithmeticDevelopedNormalDemand.covers G Q p R Z Y U T i j B mp)hit excluded(bounds 1)(bounds 2)(bounds 3)).
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply ArithmeticFusedOccurrenceCopyShiftQuery.enter;exact prior|exact old].
Qed.
Theorem fresh G Q p q i j n t l u a d g h(mp:derives G(models p))(pass:derives G(ready p q))(e:derives G(seen p n t l u a))
 (before:derives G(row p d n t l g h))(old:derives G(Not(shape true t)))(returned:derives G(shape true u))(issued:derives G(key(fixed(grant Q))true p n t l i j)):
 derives G(key(fixed Q)true p n t l i j).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J f R Z Y U T mv b;unfold key;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 eapply(recover J Q(ren f p)(ren f q)R Z Y U T(rn f i)(rn f j)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f d)(rn f g)(rn f h)b).
 - lift mv mp ArithmeticUniformStampObservers.models_ren.
 - lift mv pass ArithmeticLiftedPassStorage.ready_ren.
 - lift mv e ArithmeticLiftedPassInvariant.graph_ren.
 - lift mv before ArithmeticUniformStampObservers.row_ren.
 - pose proof(mv _ old)as v;unfold Not in v;cbn [rename_formula]in v;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in v;exact v.
 - lift mv returned ArithmeticFusedOccurrenceCopyHead.shape_ren.
 - pose proof(mv _ issued)as v;unfold key in v;rewrite ArithmeticRankedOccurrenceInduction.test_rename in v;exact v.
Qed.
Theorem answers G Q p q n t l u a d g h(mp:derives G(models p))(pass:derives G(ready p q))(e:derives G(seen p n t l u a))
 (before:derives G(row p d n t l g h))(old:derives G(Not(shape true t)))(price:derives G(ans(fixed Q)p n t l u a)):derives G(ans(fixed(grant Q))p n t l u a).
Proof.
 apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros J f i j m bi bj issued;apply imp_intro.
 pose(H:=shape true(rn f u));pose(mv:=fun X (v:derives G X)=>under _ H _ (m _ v)).
 pose proof(mv _ old)as prior;unfold Not in prior;cbn[rename_formula]in prior;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in prior.
 pose(k:=fresh _ Q(ren f p)(ren f q)i j(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f d)(rn f g)(rn f h)
 ltac:(lift mv mp ArithmeticUniformStampObservers.models_ren)ltac:(lift mv pass ArithmeticLiftedPassStorage.ready_ren)ltac:(lift mv e ArithmeticLiftedPassInvariant.graph_ren)
 ltac:(lift mv before ArithmeticUniformStampObservers.row_ren)prior(here J H)(under _ _ _ issued)).
 pose proof(mv _ price)as a0;unfold ans in a0;rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren in a0.
 eapply imp_elim;[eapply ArithmeticFusedOccurrenceCopyRequests.use;[exact a0|apply under;exact bi|apply under;exact bj|exact k]|apply here].
Qed.
End ArithmeticDevelopedNormalReturn.
Print Assumptions ArithmeticDevelopedNormalReturn.fresh.
Print Assumptions ArithmeticDevelopedNormalReturn.answers.
