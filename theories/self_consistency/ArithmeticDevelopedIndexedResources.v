(** Recover the physical copy and its operand scope at the original
    signed classifier. The chart uses the same raw and marked copy
    tables allocated by the observer, at its actual nonzero cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticAuxiliaryScope
 ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticRankedRedexCases
 ArithmeticFusedSelectedTypedMarkRegister ArithmeticFusedSelectedObserver ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedPathStart
 ArithmeticStampCopySupply ArithmeticOccurrenceCopyDescent ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedIndexedResources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation packet:=ArithmeticFusedSelectedObserver.packet.
Local Abbreviation cb:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation copy:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation model:=ArithmeticUniformStampObservers.models. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation room:=ArithmeticRankStampWitness.carrier. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation funded:=ArithmeticFusedSelectedPathStart.funded.
Definition fields (s:fs) c chart C path i:=nth i[s 29;c;chart;s 26;s 34;s 17;s 11;s 10;s 13;s 14;ArithmeticStampCopySupply.copy_cap s;C;s 30;s 31;path] Zero.
Definition certified G p s o extra C mark out c chart path(H:packet G p s o extra C mark out)(w:=fields s c chart C path):
 derives G(And(cm(cb w))(copy(cb w)(w 4)(w 5)(w 6)(w 12)(w 13)(s 36)mark)).
Proof.
 pose(cp:=ArithmeticFusedSelectedObserver.copied _ _ _ _ _ _ _ _ H);apply and_intro;apply and_intro;
 [exact(ArithmeticFusedSelectedObserver.raw_model _ _ _ _ _ _ _ _ H)|exact(and_left _ _ _ cp)|exact(ArithmeticFusedSelectedObserver.substitution _ _ _ _ _ _ _ _ H)|exact(and_left _ _ _ (and_right _ _ _ cp))].
Defined.
Definition ranked G p s o extra C mark out(H:packet G p s o extra C mark out)(zero_grade:s 32=Zero):
 derives G(ArithmeticRankedRedexCases.entry(ArithmeticUniformRankedNodes.pars p)(s 9)(s 26)(s 36)mark Zero out).
Proof. rewrite <-zero_grade;exact(and_left _ _ _ (and_left _ _ _ (ArithmeticFusedSelectedObserver.observed _ _ _ _ _ _ _ _ H))). Defined.
Definition operand_scope G X p n D t T (M:derives G(ready X))(P:derives G(model p))(space:derives G(Le(room(obs X))(p 1)))
 (typed:derives G(ty(obs X)n D t T)):derives G(ArithmeticCheckerFacts.fact(p 3)(Succ(p 1))Scope[n;t]).
Proof.
 pose(Y:=obs X);pose(src:=and_left _ _ _ M).
 assert(syntax:derives G(Le(syntax_bound Y)(p 1)))by(eapply transitive;[|exact space];apply ArithmeticRankStampNodes.capacity;unfold ArithmeticRankStampWitness.width;apply successor_right,ArithmeticDigitBounds.extend_left).
 eapply(ArithmeticAuxiliaryScope.typing_scope G(normal_bound Y)(syntax_bound Y)(p 1)(syntax_table Y)(normal_table Y)(p 3)n D t T);[exact syntax|exact(original_model _ _ src)|exact(and_left _ _ _ P)|exact(normal_model _ _ src)|exact typed|].
 exact(transitive _ _ _ _ (ArithmeticFusedSelectedTypedMarkRegister.scope_room G X n D t T typed)space).
Defined.
Theorem allocate G X p s o extra C mark out c chart path D T Result(H:packet G p s o extra C mark out)(w:=fields s c chart C path)
 (M:derives G(ready X))(source:s 0=room(obs X))(typed:derives G(ty(obs X)(w 3)D(w 5)T))
 (go:forall J f P,ext G J f->derives J(funded(ArithmeticSelectedStampWitness.ren f X)P(ren f w))->derives J(rename_formula f Result)):derives G Result.
Proof.
 pose(space:=ArithmeticFusedSelectedObserver.input_room _ _ _ _ _ _ _ _ H);rewrite source in space.
 pose(observers:=ArithmeticFusedSelectedObserver.graphs _ _ _ _ _ _ _ _ H).
 exact(ArithmeticFusedSelectedPathStart.allocate G X w(p 1)(p 3)Result(and_left _ _ _ observers)(operand_scope G X p(w 3)D(w 5)T M observers space typed)go).
Qed.
End ArithmeticDevelopedIndexedResources.
Print Assumptions ArithmeticDevelopedIndexedResources.certified.
Print Assumptions ArithmeticDevelopedIndexedResources.allocate.
