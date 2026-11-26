(** One supplementary zero-rank observer for all bounded occurrences of
    the physical sweep. After an arbitrary offset, transfer the temporary
    row back to the very same carrier. Repeated shifts allocate no larger
    carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticRankedCompaction ArithmeticRankStampShiftSupply ArithmeticRankedOffsetSupply
 ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticScopeCarrier ArithmeticFusedOccurrenceCopyRankScope ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticOffsetShiftProgram
 ArithmeticDevelopedObservedNode ArithmeticFusedSymbolicZeroSweep ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticLiftedPassConstructors.
Module ArithmeticDevelopedNormalObserver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation orig:=ArithmeticCheckerFacts.model. Local Abbreviation rm:=ArithmeticRankedRedexProgram.model. Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation W:=ArithmeticFusedOccurrenceCopyOffsetEdge.base.
Local Abbreviation O:=ArithmeticFusedOccurrenceCopyOffsetEdge.size. Local Abbreviation lim:=ArithmeticFusedOccurrenceCopyOffsetEdge.cap.
Local Abbreviation size:=ArithmeticRankStampShiftSupply.size. Local Abbreviation off:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge.
Definition room p:=Succ(Add(W p)(rank p)).
Definition carrier p:=ArithmeticRankedCompactRows.cap(room p).
Definition zero_row p Z n t l g h:=mark Z(carrier p)Zero n t l g h.
Record observer G p R Z Y U T:=Observer{
 source_raw:derives G(orig(W p)R(Succ(W p))); ranks:derives G(rm(carrier p)R(Succ(W p))Z);
 offset_raw:derives G(orig(O p)Y(Succ(O p))); offsets:derives G(ArithmeticOffsetShiftProgram.model(O p)Y(Succ(O p))U(Succ(O p)));
 raw_bound:derives G(Le Y(lim p));offset_bound:derives G(Le U(lim p));
 temporary:derives G(rm(size(carrier p)(W p))R(Succ(W p))T)
}.
Definition scope G p R Z Y U T d n t l g h (bank:observer G p R Z Y U T)(mp:derives G(ArithmeticUniformStampObservers.models p))
 (at0:derives G(ent(pars p)d n t l g h)):derives G(ArithmeticCheckerFacts.fact R(Succ(W p))Scope[n;t]).
Proof. eapply(ArithmeticFusedOccurrenceCopyRankScope.collect G p(W p)R d n t l g h mp(source_raw _ _ _ _ _ _ _ bank));[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right|exact at0]. Defined.
Definition shrink G p R Z Y U T old E m K n t l g h (bank:observer G p R Z Y U T)
 (mk:derives G(rm old E m K))(root:derives G(mark K old Zero n t l g h))(sc:derives G(ArithmeticCheckerFacts.fact R(Succ(W p))Scope[n;t]))(small:derives G(Le l(rank p))):
 derives G(zero_row p Z n t l g h).
Proof.
 eapply(ArithmeticRankedCompaction.compact G old K E m(carrier p)Z(W p)R(room p)Zero n t l g h mk root(ranks _ _ _ _ _ _ _ bank)(source_raw _ _ _ _ _ _ _ bank)sc).
 - apply reflexive.
 - apply successor_right,ArithmeticAdditionCancellation.extend_right.
 - apply ArithmeticSuccessorDeductions.successor_monotone,zero.
 - apply zero.
 - eapply(transitive _ _ (rank p));[exact small|apply successor_right,ArithmeticDigitBounds.extend_left].
Defined.
Theorem offset G p R Z Y U T n t l g h k amount m u d a b (bank:observer G p R Z Y U T)(mp:derives G(ArithmeticUniformStampObservers.models p))
 (before:derives G(zero_row p Z n t l g h))(edge:derives G(off p k amount t u))(target:derives G(ent(pars p)d m u l a b)):
 derives G(zero_row p Z m u l g h).
Proof.
 pose(sc:=scope G p R Z Y U T d m u l a b bank mp target).
 pose(op:=ArithmeticFusedOccurrenceCopyOffsetEdge.read G p k amount t u Y U(raw_bound _ _ _ _ _ _ _ bank)(offset_bound _ _ _ _ _ _ _ bank)(offset_raw _ _ _ _ _ _ _ bank)(offsets _ _ _ _ _ _ _ bank)edge).
 pose(moved:=ArithmeticRankedOffsetSupply.observed G(carrier p)Z R(Succ(W p))(W p)R T(O p)U Y Zero n t l g h k amount m u
 (ranks _ _ _ _ _ _ _ bank)before(source_raw _ _ _ _ _ _ _ bank)(temporary _ _ _ _ _ _ _ bank)(offsets _ _ _ _ _ _ _ bank)op sc).
 exact(shrink G p R Z Y U T _ _ _ _ m u l g h bank(temporary _ _ _ _ _ _ _ bank)moved sc(ArithmeticRankedCompactRows.field G(pars p)d m u l a b 3 target)).
Qed.
Definition stable G p R Z Y U T n t l g h m u a (bank:observer G p R Z Y U T)
 (before:derives G(zero_row p Z n t l g h))(passes:derives G(ArithmeticLiftedPassConstructors.tables(ArithmeticLiftedPassStorage.fields p)))
 (edge:derives G(ArithmeticLiftedPassRows.edge p m t l u a)):derives G(And(Eq u t)(Eq a l)).
Proof.
 pose(P:=fun j=>nth j[carrier p;Z;R;Succ(W p)]Zero).
 exact(ArithmeticFusedSymbolicZeroSweep.fixed G P(ArithmeticLiftedPassStorage.fields p)n t l g h m u a(ranks _ _ _ _ _ _ _ bank)before passes edge).
Defined.
End ArithmeticDevelopedNormalObserver.
Print Assumptions ArithmeticDevelopedNormalObserver.offset.
Print Assumptions ArithmeticDevelopedNormalObserver.stable.
