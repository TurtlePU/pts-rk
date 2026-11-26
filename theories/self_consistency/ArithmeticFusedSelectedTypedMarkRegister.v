(** Register the original mark and its unchanged grade and flag in the
    actual history observer. The original typed row pays for scope at
    this observer; the two markers use the same original rank carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAuxiliaryScope ArithmeticCallEnvelope
 ArithmeticRawExponentBudget ArithmeticNumericEnvelopes ArithmeticRankStampBudget ArithmeticRankStampNodes ArithmeticRankStampWitness ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticRankedCompactRows ArithmeticRankedUniformObserver ArithmeticRankedCompaction
 ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticRankedRedexCases ArithmeticTypedEnvironmentSyntax ArithmeticExponentLaws ArithmeticScopeCarrier.
Module ArithmeticFusedSelectedTypedMarkRegister.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier. Local Abbreviation width:=ArithmeticRankStampWitness.width.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation sub:=ArithmeticRankedRedexCases.entry.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation scal:=ArithmeticRankedUniformObserver.scalar. Local Abbreviation exp0 P:=(ArithmeticRawExponentBudget.exponent Zero(ArithmeticNumericEnvelopes.ambient(width P))(normal_bound P)).
Definition scope_room G X n D t T (H:derives G(ty(obs X)n D t T)):derives G(Le(invoke Scope[n;t])(carrier(obs X))).
Proof.
 pose(P:=obs X);pose(a:=exp0 P).
 eapply transitive;[eapply(ArithmeticCallEnvelope.call_bound G a Scope[n;t]);[apply ArithmeticRawExponentBudget.small|repeat split;first[apply ArithmeticRankStampBudget.field,ArithmeticRankStampNodes.width_le;exact(ArithmeticRankStampNodes.visible G P n D t T 0 H)|
 apply ArithmeticRankStampBudget.field,ArithmeticRankStampNodes.width_le;exact(ArithmeticRankStampNodes.visible G P n D t T 2 H)|exact tt]]|].
 apply ArithmeticExponentLaws.monotone;apply (ArithmeticCallEnvelope.level_increases 4).
Qed.
Theorem register G X p n D t T l g h (M:derives G(ready X))(P:derives G(models p))(room:derives G(Le(carrier(obs X))(p 1)))
 (T0:derives G(ty(obs X)n D t T))(H:derives G(payload X n D t g l h)):derives G(sub(pars p)Zero n t l g h).
Proof.
 pose(Y:=obs X);pose(bound:=and_left _ _ _ H);pose(R:=and_left _ _ _ (and_right _ _ _ bound)).
 pose(raw:=and_left _ _ _ P);pose(src:=and_left _ _ _ M);pose(old:=and_left _ _ _ (and_right _ _ _ M)).
 assert(syntax:derives G(Le(syntax_bound Y)(p 1)))by(eapply transitive;[|exact room];apply ArithmeticRankStampNodes.capacity;unfold width;apply successor_right,ArithmeticDigitBounds.extend_left).
 assert(sc:derives G(ArithmeticCheckerFacts.fact(p 3)(Succ(p 1))Scope[n;t])).
 { eapply(ArithmeticAuxiliaryScope.typing_scope G(normal_bound Y)(syntax_bound Y)(p 1)(syntax_table Y)(normal_table Y)(p 3)n D t T);[exact syntax|exact(original_model _ _ src)|exact raw|exact(normal_model _ _ src)|exact T0|exact(transitive _ _ _ _ (scope_room G X n D t T T0)room)]. }
 assert(W:derives G(Le(p 1)(scal(p 0)(p 1)(p 2))))by(apply successor_right;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]).
 eapply(ArithmeticRankedCompaction.compact G(carrier Y)(ranks X)(syntax_table Y)(Succ(syntax_bound Y))(rank p)(p 4)(p 1)(p 3)(scal(p 0)(p 1)(p 2)) Zero n t l g h);
 [exact old|exact R|eapply and_left;eapply and_right;exact P|exact raw|exact sc|apply reflexive|exact W|apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply zero|
 eapply transitive;[exact(ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 3 R)|exact(transitive _ _ _ _ room W)]].
Qed.
End ArithmeticFusedSelectedTypedMarkRegister.
Print Assumptions ArithmeticFusedSelectedTypedMarkRegister.register.
