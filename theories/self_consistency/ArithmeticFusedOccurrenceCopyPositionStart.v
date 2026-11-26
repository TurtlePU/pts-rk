(** Every actual guarded firing seeds the synchronized-address table at
    its real body and output, alongside its registered parent pass and
    its raw/decorated substitution in the same observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticUniformStampObservers ArithmeticUniformRankedNodes
 ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply
 ArithmeticLiftedPassStorage ArithmeticLiftedPassRows ArithmeticLiftedPassEdges ArithmeticLiftedPassBeta ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyFixedSite
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedSelectedOrigins ArithmeticFusedOccurrenceCopyPosition
 ArithmeticFusedOccurrenceCopyPositionWalk.
Module ArithmeticFusedOccurrenceCopyPositionStart.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term). Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyPosition.model. Local Abbreviation live:=ArithmeticFusedOccurrenceCopyPosition.addressed.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lex Q).
Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested lex Q)Q)).
Local Abbreviation graph:=ArithmeticLiftedPassRows.edge. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyFixedSite.fixed.
Definition seed p (s r:fs) l Z:=And(graph p(s 1)(ArithmeticUniformSweepBetaSource.app s)(ArithmeticUniformSweepBetaSource.label s)(r 9)l)
 (And(moves(fixed p)Zero(r 6)(r 7)(r 3)(r 11)(r 9)l)(live Z(size(rank p))(r 3)(r 11)(r 9)l Zero Zero(r 3)(r 11)(r 9)l)).
Theorem at_firing G Q p q old s d r P C l h Z (M:derives G(model(size(rank p))Z))(R:derives G(ArithmeticLiftedPassStorage.ready p q))
 (S:site G(full Q)p q d(Application old)s(r 9))(D:derives G(edges q old s r))(V:derives G(call(full Q)p d old s r))
 (F:frame G p old s d r P)(A:derives G(cert(worker p s r d)C l h))(N:derives G(post p s r d l h)):derives G(seed p s r l Z).
Proof.
 pose(parts:=ArithmeticLiftedPassEdges.children G(core Q)p d(Application old)s _ _ _ _ _ _ V).
 pose(body:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F))))).
 pose(result:=and_left _ _ _ (and_left _ _ _ N));apply and_intro.
 - eapply(ArithmeticLiftedPassBeta.install_beta G p q old s d r P C l h R D F A N (ArithmeticUniformSweepSite.parent S));[eapply and_left|eapply and_right];exact parts.
 - apply and_intro;[exact(ArithmeticFusedOccurrenceCopyFixedSite.root G p q old s d r P C l h R D F A)|].
   eapply ArithmeticFusedOccurrenceCopyPositionWalk.root;[exact M|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2 body)|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 3 body)|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2 result)|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 3 result)].
Qed.
End ArithmeticFusedOccurrenceCopyPositionStart.
Print Assumptions ArithmeticFusedOccurrenceCopyPositionStart.at_firing.
