(** The active rank induction uses a fresh bounded address table for
    each registered beta. The operator interface receives the genuine
    path model, the installed parent pass and copy, and its exact roots. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticStampCopySupply ArithmeticGuardedContractumAmbient ArithmeticRankedSubstitutionResult
 ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply
 ArithmeticLiftedPassStorage ArithmeticLiftedPassEdges ArithmeticLiftedPassInvariant ArithmeticOffsetSubstitutionSetup ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedOriginRules
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyUniform
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyRootedSite
 ArithmeticFusedOccurrenceCopyRooted ArithmeticFusedOccurrenceCopyPositionStart ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyRootedChildren ArithmeticFusedOccurrenceCopyRootedNode
 ArithmeticFusedOccurrenceCopyRootedExecution ArithmeticFiniteSetActions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyRootedDeadline.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lex(fixed Q)).
Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested lex(fixed Q))(fixed Q))).
Local Abbreviation tables:=ArithmeticFusedOccurrenceCopyBetaEdge.tables. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation pol:=ArithmeticFusedOccurrenceCopyRootedNode.policy.
Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyPosition.model. Local Abbreviation seed:=ArithmeticFusedOccurrenceCopyPositionStart.seed.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation op:=ArithmeticFusedOccurrenceCopyOperand.motive.
Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyRooted.motive. Local Abbreviation fields:=ArithmeticFusedOccurrenceCopyRootedExecution.fields. Local Abbreviation rooms:=ArithmeticFusedOccurrenceCopyRootedChildren.rooms.
Local Abbreviation rg:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition basis(r:fs)l i:=nth i[r 3;r 11;r 9;l]Zero.
Definition root_rooms G p old s d r P l h(F:frame G p old s d r P)(N:derives G(post p s r d l h)):rooms G p(basis r l).
Proof.
 pose(body:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F))))).
 pose(result:=and_left _ _ _ (and_left _ _ _ N));intros i hi;do 4(destruct i as[|i];[first[exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2 body)|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 3 body)|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2 result)|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 3 result)]|]);lia.
Defined.
Theorem at_model G Q p q old s d r P C l h Z (M:derives G(model(size(rank p))Z))
 (S:site G(full Q)p q d(Application old)s(r 9))(E:derives G(edges q old s r))(V:derives G(call(full Q)p d old s r))
 (F:frame G p old s d r P)(cp:derives G(cert(worker p s r d)C l h))(N:derives G(post p s r d l h))
 (policy:derives G(seed p s r l Z)->pol G Q p(tables p s r d C)P s r Z(basis r l)):derives G(good(fixed Q)p(s 1)(r 9)l).
Proof.
 pose(R:=ArithmeticLiftedPassInvariant.graphs _ (core Q) _ _ (ArithmeticUniformSweepSite.enabled S)).
 pose(cb:=tables p s r d C);pose(tab:=and_left _ _ _ (ArithmeticFusedOccurrenceCopyBetaEdge.inner G p d old s r P C l h F cp)).
 pose(anchored:=ArithmeticFusedOccurrenceCopyPositionStart.at_firing G(fixed Q)p q old s d r P C l h Z M R S E V F cp N).
 pose(start:=ArithmeticFusedOccurrenceCopyRootedSite.at_firing G(fixed Q)p q old s d r P C l h Z M R S E V F cp N).
 eapply(ArithmeticFusedOccurrenceCopyInduction.run G(fixed Q)(mark(fixed Q)op)15 p(fields cb P s r Z(basis r l))d(s 1)(r 9)l(s 10)h).
 - eapply and_left;eapply and_right;exact(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 - eapply and_left;eapply and_left;exact N.
 - exact(ArithmeticFusedOccurrenceCopyRootedExecution.coverage G Q lex p cb P s r Z(basis r l)old d F V tab M(root_rooms G p old s d r P l h F N)(policy anchored)).
 - exact start.
Qed.
Lemma certified_ren s C l h f:rename_formula f(cert s C l h)=cert(ren f s)(rn f C)(rn f l)(rn f h).
Proof. unfold cert;cbn [rename_formula];rewrite ArithmeticStampCopySupply.graph_rename,ArithmeticGuardedContractumAmbient.copy_ren;reflexivity. Qed.
Definition fresh G p X (go:forall K f Z,ext G K f->derives K(model(size(rank(ren f p)))Z)->derives K(rename_formula f X)):derives G X.
Proof.
 pose(V:=size(rank p));eapply(eliminate 1(ArithmeticFiniteSetActions.capacity(Succ V))G(model(shift_term V)(Var 0)));[|exact(ArithmeticFusedOccurrenceCopyPosition.fresh G V)].
 unfold raise;eapply(go _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|].
 match goal with |-derives ?J _=>change(derives J (model(size(rank(ren S p)))(Var 0)))end;rewrite <-ArithmeticUniformStampObservers.rank_ren,<-ArithmeticFusedOccurrenceCopyRooted.size_ren;apply here.
Defined.
Definition operators G Q p P (s r:fs) d C l:=forall K f Z,ext G K f->derives K(model(size(rank(ren f p)))Z)->
 derives K(seed(ren f p)(ren f s)(ren f r)(rn f l)Z)->
 pol K Q(ren f p)(tables(ren f p)(ren f s)(ren f r)(rn f d)(rn f C))(rg f P)(ren f s)(ren f r)Z(basis(ren f r)(rn f l)).
Theorem at_firing G Q p q old s d r P C l h
 (S:site G(full Q)p q d(Application old)s(r 9))(E:derives G(edges q old s r))(V:derives G(call(full Q)p d old s r))
 (F:frame G p old s d r P)(cp:derives G(cert(worker p s r d)C l h))(N:derives G(post p s r d l h))(maps:operators G Q p P s r d C l):derives G(good(fixed Q)p(s 1)(r 9)l).
Proof.
 eapply(fresh G p);intros K f Z mv T;rewrite ArithmeticFusedOccurrenceCopyTreeLive.good_ren.
 pose proof(mv _ E)as es;rewrite ArithmeticLiftedPassEdges.call_edges_ren in es;pose proof(mv _ V)as vs;rewrite ArithmeticLiftedPassEdges.call_ren in vs.
 pose proof(mv _ cp)as stamped;rewrite certified_ren,(ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren p s r d f)) in stamped.
 pose proof(mv _ N)as endpoint;rewrite ArithmeticUniformSweepBeta.post_ren in endpoint.
 eapply(at_model K Q(ren f p)(ren f q)old(ren f s)(rn f d)(ren f r)(rg f P)(rn f C)(rn f l)(rn f h)Z T).
 - exact(ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ mv S).
 - exact es.
 - exact vs.
 - exact(ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ mv F).
 - exact stamped.
 - exact endpoint.
 - exact(maps K f Z mv T).
Qed.
End ArithmeticFusedOccurrenceCopyRootedDeadline.
Print Assumptions ArithmeticFusedOccurrenceCopyRootedDeadline.at_firing.
