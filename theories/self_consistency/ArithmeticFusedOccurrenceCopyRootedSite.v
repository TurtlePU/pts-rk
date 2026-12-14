(** Pack an actual active node with the same old/new endpoints and cutoff
    as the prefix table. The initial row is built from the worker, the
    physical beta edge and its two ranked endpoints. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply
 ArithmeticSelectedStampProgram ArithmeticOccurrenceCopyDescent ArithmeticUniformSweepFamily ArithmeticLiftedPassStorage ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedSelectedOrigins ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyActive ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyBetaEdge
 ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyPositionStart ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedOccurrenceCopyRooted.
Module ArithmeticFusedOccurrenceCopyRootedSite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term). Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings. Local Abbreviation obs:=ArithmeticFusedOccurrenceCopyInduction.observer. Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation op:=ArithmeticFusedOccurrenceCopyOperand.motive. Local Abbreviation extras:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action.
Local Abbreviation live:=ArithmeticFusedOccurrenceCopyPositionTrack.tracked. Local Abbreviation root:=ArithmeticFusedOccurrenceCopyRooted.active.
Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyPosition.model.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lex Q).
Local Abbreviation tables:=ArithmeticFusedOccurrenceCopyBetaEdge.tables. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Definition aux (prior:fs) Z t l u b i:=match i with 6=>Z|7=>t|8=>l|9=>u|10=>b|_=>prior i end.
Definition env p cb a Z t l u b:=settings 11 p cb(aux a Z t l u b).
Definition select(p:fs)n k t l g:=ArithmeticSelectedStampProgram.selected(p 9)(guard p)n k t l g.
Definition insert G Q p cb a Z orig lab dest stamp n t l old label d g h arg mark price k address
 (rootroom:derives G(Le orig(rank p)))(position:derives G(live Z(rank p)orig lab dest stamp address k old label t l))
 (prior:derives G(row p d(Succ n)old label g h))(D:derives G(good Q p(Succ n)old label))
 (off:derives G(action(settings 6 p cb a)k n arg mark price Zero))
 (H:derives G(select p(Succ n)k old label price))(C:derives G(moves cb k arg mark old label t l)):
 derives G(root Q op(env p cb a Z orig lab dest stamp)n t l).
Proof.
 pose(w:=fun z=>nth z[old;label;d;g;h;arg;mark;price;k;address]Zero);pose(e:=env p cb a Z orig lab dest stamp).
 assert(E:forall i,obs 15 e i=p i)by(apply ArithmeticFusedOccurrenceCopyInduction.recover).
 assert(B:rank(obs 15 e)=rank p)by(unfold rank;repeat rewrite E;reflexivity).
 eapply (ArithmeticFusedOccurrenceCopyRooted.pack G Q op e n t l w);[apply and_intro|rewrite B;exact rootroom].
 - unfold ArithmeticFusedOccurrenceCopyActive.body;rewrite(ArithmeticUniformSweepActions.row_ext _ p _ _ _ _ _ _ E),(ArithmeticFusedOccurrenceCopyTreeLive.good_ext _ _ p _ _ _ E).
   apply and_intro;[exact prior|apply and_intro;[exact D|apply and_intro;[exact off|apply and_intro;[|exact C]]]].
   unfold select in *;unfold guard,rank;repeat rewrite E;exact H.
 - unfold ArithmeticFusedOccurrenceCopyRooted.track;rewrite B;exact position.
Defined.
Theorem at_firing G Q p q old s d r P C l h Z (M:derives G(model(size(rank p))Z))(R:derives G(ready p q))
 (S:site G(full Q)p q d(Application old)s(r 9))(E:derives G(edges q old s r))(V:derives G(call(full Q)p d old s r))
 (F:frame G p old s d r P)(cp:derives G(cert(worker p s r d)C l h))(N:derives G(post p s r d l h)):
 derives G(root Q op(env p(tables p s r d C)(extras P(s 1)(r 6)(r 7)(s 7))Z(r 3)(r 11)(r 9)l)(s 1)(r 9)l).
Proof.
 pose(fr:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ F);pose(prior:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ fr))).
 pose(seed:=ArithmeticFusedOccurrenceCopyPositionStart.at_firing G Q p q old s d r P C l h Z M R S E V F cp N).
 pose(act:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F cp).
 pose(eqs:=ArithmeticFusedOccurrenceCopyMotive.compare G(ArithmeticFusedOccurrenceCopyDeep.nested lex Q)Q p q d old s r P S V F).
 assert(raw:derives G(good Q p(s 1)(binary TLam(r 2)(r 3))(r 4)))by(eapply ArithmeticFusedOccurrenceCopyDeep.root;eapply and_left;eapply and_right;eapply and_left;exact V).
 assert(lam:derives G(good Q p(s 1)(binary TLam(r 2)(r 3))(bind(s 6)(r 14)(r 10)(r 11)))).
 { eapply ArithmeticFusedOccurrenceCopyTreeLive.change;[apply eq_reflexivity|apply eq_reflexivity|eapply and_left;exact fr|exact raw]. }
 pose(kids:=ArithmeticFusedOccurrenceCopyTreeLive.children G Q p true true(s 1)(r 2)(r 3)(r 10)(r 11)(s 6)(r 14)lam).
 eapply(insert G Q p(tables p s r d C)(extras P(s 1)(r 6)(r 7)(s 7))Z(r 3)(r 11)(r 9)l(s 1)(r 9)l(r 3)(r 11)d(r 13)(r 16)(r 6)(r 7)(s 7)Zero Zero).
 - exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2(and_left _ _ _ prior)).
 - apply ArithmeticFusedOccurrenceCopyPositionTrack.root;do 2 eapply and_right;exact seed.
 - exact prior.
 - eapply and_right;exact kids.
 - pose(fam:=ArithmeticUniformSweepBetaSource.family _ _ _ _ _ _ _ F).
   apply and_intro;[apply symmetry;apply arithmetic,addition_zero|apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|]]].
   eapply(ArithmeticFusedOccurrenceCopyOperand.origin G P(s 1)(r 6));[eapply and_left;exact fam|eapply ArithmeticUniformSweepFamily.argument;[exact fam|eapply ArithmeticUniformSweepBetaSource.observers;exact F|eapply ArithmeticUniformSweepBetaSource.arg_scope;exact F]].
 - eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact fr];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;eapply and_left;exact eqs].
 - eapply and_right;exact act.
Qed.
End ArithmeticFusedOccurrenceCopyRootedSite.
Print Assumptions ArithmeticFusedOccurrenceCopyRootedSite.at_firing.
