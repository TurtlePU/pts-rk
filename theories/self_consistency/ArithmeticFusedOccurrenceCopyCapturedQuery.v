(** A captured operator inherits a query on the earlier physical right
    operand, including its reducing, nonlambda, and nonzero-depth cases.
    Both transitions refer to the same preceding firing and label. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows
 ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepFamily
 ArithmeticLiftedPassEdges ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftCoherenceSetup ArithmeticOccurrenceCopyDescent
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyActiveSite
 ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyCanonicalQuery
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyShiftClosure ArithmeticFusedOccurrenceCopySweepClosure ArithmeticFusedOccurrenceCopySweep ArithmeticFusedSelectedOrigins.
Module ArithmeticFusedOccurrenceCopyCapturedQuery.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation hit:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action. Local Abbreviation args:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key. Local Abbreviation motive:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lex Q).
Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested lex Q)Q)).
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation src:=ArithmeticOffsetSubstitutionSetup.source_bound. Local Abbreviation src_table:=ArithmeticOffsetSubstitutionSetup.source_table.
Local Abbreviation dst:=ArithmeticOffsetSubstitutionSetup.raw_source_bound. Local Abbreviation dst_table:=ArithmeticOffsetSubstitutionSetup.raw_source_table.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H)in get r].
Theorem returned G Q p q old s r P d i j
 (S:site G(full(motive Q))p q d(Application old)s(r 9))(V:derives G(call(full(motive Q))p d old s r))(F:frame G p old s d r P)
 (I:derives G(Le i(rank p)))(J:derives G(Le j(rank p)))(A:derives G(key(motive Q)true p(s 1)(s 3)(s 5)i j)):
 derives G(key(motive Q)true p(s 1)(r 6)(r 7)i j).
Proof.
 pose(new:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ F))).
 pose(old0:=snd(ArithmeticUniformSweepSite.checked S)).
 pose(edge:=and_right _ _ _ (ArithmeticLiftedPassEdges.children G(core(motive Q))p d(Application old)s _ _ _ _ _ _ V)).
 eapply or_elim;[exact(classical G(shape true(r 6)))| |].
 - apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;eapply imp_elim;[apply under|apply here].
   exact(ArithmeticFusedOccurrenceCopyRequests.use G(motive Q)true p(s 1)(s 3)(s 5)(r 6)(r 7)i j
    (ArithmeticFusedOccurrenceCopyDeep.at_argument G lex(motive Q)p d old s r V)I J A).
 - eapply ArithmeticFusedOccurrenceCopySweepClosure.forward;[apply under;exact old0|apply under;exact new|apply under;exact edge|apply here|apply under;exact A].
Qed.
Theorem selected G Q p cb s r P old d n k y l g t a u z e v h i j (F:frame G p old s d r P)(M:derives G(cm cb))
 (on:derives G(action(settings 6 p cb(args P(s 1)(r 6)(r 7)(s 7)))k n y l g Zero))(cp:derives G(move cb k y l t a u z))(picked:derives G(hit cb k t))
 (target:derives G(entry(pars p)e n u z v h))(prior:derives G(key(motive Q)true p(s 1)(r 6)(r 7)i j)):derives G(key(motive Q)true p n u z i j).
Proof.
 pose(same:=ArithmeticFusedOccurrenceCopyBetaEdge.selected G cb k y l t a u z M cp picked);pose(en:=and_left _ _ _ on);pose(el:=and_left _ _ _ (and_right _ _ _ on)).
 pose(m:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F);pose(fam:=ArithmeticUniformSweepBetaSource.family _ _ _ _ _ _ _ F);pose(cond:=and_left _ _ _ fam).
 pose(prev:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ F))).
 pose(c:=ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ cond);pose(off0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ on))).
 assert (cohere:derives G(Eq z(r 7)))by(eapply transitivity;[get same|exact el]).
 assert (oldscope:derives G(raw(src_table P)(Succ(src P))Scope[s 1;r 6]))by(eapply ArithmeticUniformSweepFamily.argument;[exact fam|exact m|eapply ArithmeticUniformSweepBetaSource.arg_scope;exact F]).
 assert (cap:derives G(Le k(src P)))by(eapply transitive;[|eapply and_left;eapply and_right;exact fam];eapply transitive;[|exact(ArithmeticRankedCompactRows.field G(pars p)e n u z v h 1 target)];eapply right_equality;[apply symmetry;exact en|apply ArithmeticDigitBounds.extend_left]).
 pose(dest:=ArithmeticOffsetSubstitutionCarrier.offset_scope G P(s 1)Zero k(r 6)y cond cap(zero G _)oldscope off0).
 eapply ArithmeticFusedOccurrenceCopyRequests.move_key;[apply eq_reflexivity|apply symmetry;exact cohere|apply eq_reflexivity|apply eq_reflexivity|].
 eapply ArithmeticFusedOccurrenceCopyShiftClosure.forward;[exact m|exact(ArithmeticOffsetSubstitutionSetup.raw_source_model G P cond)|exact(ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ c)|exact(ArithmeticOffsetShiftCoherenceSetup.original_model _ _ c)| |exact prev| | |exact en|apply zero|exact prior].
 - eapply ArithmeticFactTransport.transport;[|exact off0];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;get same].
 - eapply ArithmeticFactTransport.transport;[|exact target];repeat first[split|exact tt|apply eq_reflexivity|exact cohere].
 - eapply ArithmeticFactTransport.transport;[|exact dest];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact en|apply symmetry;get same].
Qed.
End ArithmeticFusedOccurrenceCopyCapturedQuery.
Print Assumptions ArithmeticFusedOccurrenceCopyCapturedQuery.selected.
Print Assumptions ArithmeticFusedOccurrenceCopyCapturedQuery.returned.
